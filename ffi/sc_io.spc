// The readiness poller and the socket calls that `std/parallel/io.spc` (the reactor) and
// `std/parallel/net.spc` (TCP and UDP) are built from; prefer those. Import with `import sc_io;`. Every
// call requires `unsafe` except `sc_io_errno` and `sc_io_would_block`. Three poller backends behind one
// interface: kqueue on macOS and iOS, io_uring (with epoll fallback) on Linux and Android, WSAPoll on Windows.
//
// On Windows the poller watches SOCKETS ONLY: a socket is not a CRT file descriptor there, so `sc_io_read`
// and `sc_io_write` are recv/send and no file or pipe can be parked on. POSIX takes any descriptor.
// WASI preview 1 has no poller and no sockets: there `sc_io_new` returns null and every socket call fails
// with ENOTSUP; `sc_io_wait_fd` and the descriptor calls work.
import atomic;
import errno;
import fcntl;
import sc_runtime;
import stdlib;
import unistd;
import std::mem::ptr;

/// Interest and readiness bits of the poller.
pub const RD: i32 = 1;
pub const WR: i32 = 2;
/// Registration error reported back from a batched changelist poll (`sc_io_wait_batch`).
pub const ERR: i32 = 4;
/// Most events one `sc_io_wait` returns; each is three `i32` values in the output buffer.
pub const EV_MAX: i32 = 256;

// Descriptor numbers the epoll interest table covers: the reactor's record bound (`REC_MAX` in
// std/parallel/io.spc).
@platform(linux | android)
const FD_CAP: usize = 4194304;

// ---- C bindings ------------------------------------------------------------------------------------------

@platform(!windows)
extern "C" "errno.h" {
    @platform(macos | ios | linux | android)
    const EINVAL: i32 = 22;
    @platform(macos | ios)
    const EAGAIN: i32 = 35;
    @platform(macos | ios)
    const EWOULDBLOCK: i32 = 35;
    @platform(macos | ios)
    const EINPROGRESS: i32 = 36;
    @platform(macos | ios)
    const EINTR: i32 = 4;
    @platform(macos | ios)
    const EHOSTUNREACH: i32 = 65;

    @platform(linux | android)
    const EAGAIN: i32 = 11;
    @platform(linux | android)
    const EWOULDBLOCK: i32 = 11;
    @platform(linux | android)
    const EINPROGRESS: i32 = 115;
    @platform(linux | android)
    const EINTR: i32 = 4;
    @platform(linux | android)
    const EHOSTUNREACH: i32 = 113;
    @platform(linux | android)
    const EPERM: i32 = 1;
    @platform(linux | android)
    const ENOENT: i32 = 2;
    @platform(linux | android)
    const EEXIST: i32 = 17;
    @platform(linux | android)
    const EMFILE: i32 = 24;
    @platform(linux | android)
    const ETIME: i32 = 62;

    @platform(wasm)
    const EAGAIN: i32 = 6;
    @platform(wasm)
    const EWOULDBLOCK: i32 = 6;
    @platform(wasm)
    const EINPROGRESS: i32 = 26;
    @platform(wasm)
    const EINTR: i32 = 27;
    @platform(wasm)
    const ENOTSUP: i32 = 58;
}

@platform(!windows)
extern "C" "fcntl.h" {
    const F_GETFL: i32 = 3;
    const F_SETFL: i32 = 4;
    @platform(macos | ios)
    const O_NONBLOCK: i32 = 4;
    @platform(linux | android)
    const O_NONBLOCK: i32 = 0x800;
    @platform(wasm)
    const O_NONBLOCK: i32 = 4;
    @platform(macos | ios)
    const F_SETFD: i32 = 2;
    @platform(macos | ios)
    const FD_CLOEXEC: i32 = 1;
}

@platform(macos | ios)
type nfds_t = u32;
@platform(linux | android | wasm)
type nfds_t = stdlib::c_ulong;

@platform(!windows)
extern "C" "poll.h" {
    struct pollfd {
        pub fd: i32,
        pub events: i16,
        pub revents: i16,
    }
    fn poll(fds: *mut pollfd, n: nfds_t, timeout_ms: i32) i32;
    const POLLIN: i16 = 1;
    @platform(macos | ios | linux | android)
    const POLLOUT: i16 = 4;
    @platform(wasm)
    const POLLOUT: i16 = 2;
}

// A socket as the system names it: a descriptor on POSIX, a handle-sized SOCKET on Windows.
@platform(macos | ios | linux | android)
type Sock = i32;
@platform(windows)
type Sock = usize;
@platform(macos | ios | linux | android)
type socklen_t = u32;
@platform(windows)
type socklen_t = i32;
// The width of a buffer length in recv/send/sendto/recvfrom.
@platform(macos | ios | linux | android)
type BufLen = usize;
@platform(windows)
type BufLen = i32;

@platform(macos | ios | linux | android)
extern "C" "sys/socket.h" {
    @platform(macos | ios)
    struct sockaddr {
        pub sa_len: u8,
        pub sa_family: u8,
        pub sa_data: [char; 14],
    }
    @platform(linux | android)
    struct sockaddr {
        pub sa_family: u16,
        pub sa_data: [char; 14],
    }
    @import("struct sockaddr_storage")
    @layout(128, 8)
    type sockaddr_storage;

    fn socket(domain: i32, kind: i32, protocol: i32) i32;
    fn accept(fd: i32, addr: *mut sockaddr, len: *mut socklen_t) i32;
    fn bind(fd: i32, addr: *const sockaddr, len: socklen_t) i32;
    fn listen(fd: i32, backlog: i32) i32;
    fn connect(fd: i32, addr: *const sockaddr, len: socklen_t) i32;
    fn getsockname(fd: i32, addr: *mut sockaddr, len: *mut socklen_t) i32;
    fn getsockopt(fd: i32, level: i32, name: i32, val: *mut void, len: *mut socklen_t) i32;
    fn setsockopt(fd: i32, level: i32, name: i32, val: *const void, len: socklen_t) i32;
    fn sendto(fd: i32, buf: *const void, n: usize, flags: i32, addr: *const sockaddr, len: socklen_t) isize;
    fn recvfrom(fd: i32, buf: *mut void, n: usize, flags: i32, addr: *mut sockaddr, len: *mut socklen_t) isize;

    const AF_UNSPEC: i32 = 0;
    const AF_INET: i32 = 2;
    const SOCK_STREAM: i32 = 1;
    const SOCK_DGRAM: i32 = 2;
    @platform(macos | ios)
    const AF_INET6: i32 = 30;
    @platform(macos | ios)
    const SOL_SOCKET: i32 = 0xFFFF;
    @platform(macos | ios)
    const SO_REUSEADDR: i32 = 4;
    @platform(macos | ios)
    const SO_ERROR: i32 = 0x1007;
    @platform(linux | android)
    const AF_INET6: i32 = 10;
    @platform(linux | android)
    const SOL_SOCKET: i32 = 1;
    @platform(linux | android)
    const SO_REUSEADDR: i32 = 2;
    @platform(linux | android)
    const SO_ERROR: i32 = 4;
    @platform(linux | android)
    const SOCK_CLOEXEC: i32 = 0x80000;
}

// sys/socket.h declares accept4 only under _GNU_SOURCE, which the build does not define: a block without
// a header gives it a prototype from this declaration.
@platform(linux | android)
extern "C" {
    fn accept4(fd: i32, addr: *mut sockaddr, len: *mut socklen_t, flags: i32) i32;
}

@platform(macos | ios | linux | android)
extern "C" "netinet/in.h" {
    struct in_addr {
        pub s_addr: u32,
    }
    @import("struct in6_addr")
    @layout(16, 4)
    type in6_addr;
    @platform(macos | ios)
    struct sockaddr_in {
        pub sin_len: u8,
        pub sin_family: u8,
        pub sin_port: u16,
        pub sin_addr: in_addr,
        pub sin_zero: [char; 8],
    }
    @platform(linux | android)
    struct sockaddr_in {
        pub sin_family: u16,
        pub sin_port: u16,
        pub sin_addr: in_addr,
        pub sin_zero: [u8; 8],
    }
    @platform(macos | ios)
    struct sockaddr_in6 {
        pub sin6_len: u8,
        pub sin6_family: u8,
        pub sin6_port: u16,
        pub sin6_flowinfo: u32,
        pub sin6_addr: in6_addr,
        pub sin6_scope_id: u32,
    }
    @platform(linux | android)
    struct sockaddr_in6 {
        pub sin6_family: u16,
        pub sin6_port: u16,
        pub sin6_flowinfo: u32,
        pub sin6_addr: in6_addr,
        pub sin6_scope_id: u32,
    }
    const IPPROTO_TCP: i32 = 6;
}

@platform(macos | ios | linux | android)
extern "C" "netinet/tcp.h" {
    const TCP_NODELAY: i32 = 1;
}

@platform(macos | ios | linux | android)
extern "C" "netdb.h" {
    // BSD order (Darwin, Bionic): the canonical name before the address.
    @platform(macos | ios | android)
    struct addrinfo {
        pub ai_flags: i32,
        pub ai_family: i32,
        pub ai_socktype: i32,
        pub ai_protocol: i32,
        pub ai_addrlen: socklen_t,
        pub ai_canonname: *mut char,
        pub ai_addr: *mut sockaddr,
        pub ai_next: *mut addrinfo,
    }
    @platform(linux)
    struct addrinfo {
        pub ai_flags: i32,
        pub ai_family: i32,
        pub ai_socktype: i32,
        pub ai_protocol: i32,
        pub ai_addrlen: socklen_t,
        pub ai_addr: *mut sockaddr,
        pub ai_canonname: *mut char,
        pub ai_next: *mut addrinfo,
    }
    fn getaddrinfo(node: *const char, service: *const char, hints: *const addrinfo, res: *mut *mut addrinfo) i32;
    fn freeaddrinfo(ai: *mut addrinfo);
    const AI_PASSIVE: i32 = 1;
    @platform(macos | ios | android)
    const EAI_SYSTEM: i32 = 11;
    @platform(linux)
    const EAI_SYSTEM: i32 = -11;
}

@platform(macos | ios)
extern "C" "time.h" {
    struct timespec {
        pub tv_sec: i64,
        pub tv_nsec: i64,
    }
}

// `struct kevent` is `#pragma pack(4)` in the header: no padding, aligned to 4.
@platform(macos | ios)
extern "C" "sys/event.h" {
    @packed
    @align(4)
    struct kevent {
        pub ident: usize,
        pub filter: i16,
        pub flags: u16,
        pub fflags: u32,
        pub data: isize,
        pub udata: *mut void,
    }
    fn kqueue() i32;
    @import("kevent")
    fn kevent_call(
        kq: i32,
        changes: *const kevent,
        nchanges: i32,
        events: *mut kevent,
        nevents: i32,
        timeout: *const timespec,
    ) i32;
    const EVFILT_READ: i16 = -1;
    const EVFILT_WRITE: i16 = -2;
    const EV_ADD: u16 = 0x1;
    const EV_ONESHOT: u16 = 0x10;
    const EV_ERROR: u16 = 0x4000;
    const EV_EOF: u16 = 0x8000;
}

// `struct epoll_event` is packed on x86-64 only (12 bytes there, 16 on aarch64).
@platform(linux | android)
extern "C" "sys/epoll.h" {
    union epoll_data {
        pub ptr: *mut void,
        pub fd: i32,
        @import("u32")
        pub v32: u32,
        @import("u64")
        pub v64: u64,
    }
    @arch(x86_64)
    @packed
    struct epoll_event {
        pub events: u32,
        pub data: epoll_data,
    }
    @arch(aarch64)
    struct epoll_event {
        pub events: u32,
        pub data: epoll_data,
    }
    fn epoll_create1(flags: i32) i32;
    fn epoll_ctl(epfd: i32, op: i32, fd: i32, ev: *mut epoll_event) i32;
    fn epoll_wait(epfd: i32, evs: *mut epoll_event, max: i32, timeout_ms: i32) i32;
    const EPOLLIN: u32 = 0x1;
    const EPOLLOUT: u32 = 0x4;
    const EPOLLERR: u32 = 0x8;
    const EPOLLHUP: u32 = 0x10;
    const EPOLLRDHUP: u32 = 0x2000;
    const EPOLLONESHOT: u32 = 0x40000000;
    const EPOLL_CTL_ADD: i32 = 1;
    const EPOLL_CTL_MOD: i32 = 3;
    const EPOLL_CLOEXEC: i32 = 0x80000;
}

@platform(linux | android)
extern "C" "sys/eventfd.h" {
    fn eventfd(count: u32, flags: i32) i32;
    const EFD_CLOEXEC: i32 = 0x80000;
    const EFD_NONBLOCK: i32 = 0x800;
}

@platform(linux | android)
extern "C" "sys/mman.h" {
    fn mmap(addr: *mut void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) *mut void;
    fn munmap(addr: *mut void, len: usize) i32;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_SHARED: i32 = 0x01;
    const MAP_POPULATE: i32 = 0x8000;
}

@platform(linux | android)
extern "C" {
    fn syscall(num: stdlib::c_long, ...) stdlib::c_long;
}

// Linux io_uring UAPI structs and constants (frozen kernel ABI since Linux 5.1; EXT_ARG since 5.11).
@platform(linux | android)
const SYS_IO_URING_SETUP: stdlib::c_long = 425;
@platform(linux | android)
const SYS_IO_URING_ENTER: stdlib::c_long = 426;
@platform(linux | android)
const IORING_SETUP_CQSIZE: u32 = 1 << 3;
@platform(linux | android)
const IORING_FEAT_SINGLE_MMAP: u32 = 1 << 0;
@platform(linux | android)
const IORING_FEAT_EXT_ARG: u32 = 1 << 8;
@platform(linux | android)
const IORING_OFF_SQ_RING: i64 = 0;
@platform(linux | android)
const IORING_OFF_SQES: i64 = 0x10000000;
@platform(linux | android)
const IORING_ENTER_GETEVENTS: u32 = 1 << 0;
@platform(linux | android)
const IORING_ENTER_EXT_ARG: u32 = 1 << 3;
@platform(linux | android)
const IORING_OP_POLL_ADD: u8 = 6;
@platform(linux | android)
const IORING_OP_POLL_REMOVE: u8 = 7;
@platform(linux | android)
const POLL_IN_U32: u32 = 0x0001;
@platform(linux | android)
const POLL_OUT_U32: u32 = 0x0004;
@platform(linux | android)
const POLL_ERR_U32: u32 = 0x0008;
@platform(linux | android)
const POLL_HUP_U32: u32 = 0x0010;
@platform(linux | android)
const POLL_NVAL_U32: u32 = 0x0020;
@platform(linux | android)
const POLL_RDHUP_U32: u32 = 0x2000;
@platform(linux | android)
const URING_SQ_ENTRIES: u32 = 512;
@platform(linux | android)
const URING_CQ_ENTRIES: u32 = 1024;
@platform(linux | android)
const URING_WAKE_TAG: u64 = 0xFFFFFFFFFFFFFFFF;
@platform(linux | android)
const URING_CANCEL_TAG: u64 = 0xFFFFFFFFFFFFFFFE;

@platform(linux | android)
@ordered
struct IoSqRingOffsets {
    pub head: u32,
    pub tail: u32,
    pub ring_mask: u32,
    pub ring_entries: u32,
    pub flags: u32,
    pub dropped: u32,
    pub array: u32,
    pub resv1: u32,
    pub user_addr: u64,
}

@platform(linux | android)
@ordered
struct IoCqRingOffsets {
    pub head: u32,
    pub tail: u32,
    pub ring_mask: u32,
    pub ring_entries: u32,
    pub overflow: u32,
    pub cqes: u32,
    pub flags: u32,
    pub resv1: u32,
    pub user_addr: u64,
}

@platform(linux | android)
@ordered
struct IoUringParams {
    pub sq_entries: u32,
    pub cq_entries: u32,
    pub flags: u32,
    pub sq_thread_cpu: u32,
    pub sq_thread_idle: u32,
    pub features: u32,
    pub wq_fd: u32,
    pub resv: [u32; 3],
    pub sq_off: IoSqRingOffsets,
    pub cq_off: IoCqRingOffsets,
}

@platform(linux | android)
@ordered
struct IoUringSqe {
    pub opcode: u8,
    pub flags: u8,
    pub ioprio: u16,
    pub fd: i32,
    pub off: u64,
    pub addr: u64,
    pub len: u32,
    pub op_flags: u32,
    pub user_data: u64,
    pub pad: [u64; 3],
}

@platform(linux | android)
@ordered
struct IoUringCqe {
    pub user_data: u64,
    pub res: i32,
    pub flags: u32,
}

@platform(linux | android)
@ordered
struct KernelTimespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

@platform(linux | android)
@ordered
struct IoUringGetEventsArg {
    pub sigmask: u64,
    pub sigmask_sz: u32,
    pub pad: u32,
    pub ts: u64,
}

// Winsock, in ws2_32.
@platform(windows)
@link("ws2_32")
extern "C" "ws2tcpip.h" {
    @import("WSADATA")
    @layout(408, 8)
    type WSADATA;
    struct sockaddr {
        pub sa_family: u16,
        pub sa_data: [char; 14],
    }
    @import("struct sockaddr_storage")
    @layout(128, 8)
    type sockaddr_storage;
    // `s_addr` is the header's macro for the union member `S_un.S_addr`.
    struct in_addr {
        pub s_addr: u32,
    }
    @import("struct in6_addr")
    @layout(16, 2)
    type in6_addr;
    struct sockaddr_in {
        pub sin_family: i16,
        pub sin_port: u16,
        pub sin_addr: in_addr,
        pub sin_zero: [char; 8],
    }
    // `sin6_scope_id` is a member of an unnamed union, the last member of the record.
    struct sockaddr_in6 {
        pub sin6_family: i16,
        pub sin6_port: u16,
        pub sin6_flowinfo: u32,
        pub sin6_addr: in6_addr,
        pub sin6_scope_id: u32,
    }
    struct addrinfo {
        pub ai_flags: i32,
        pub ai_family: i32,
        pub ai_socktype: i32,
        pub ai_protocol: i32,
        pub ai_addrlen: usize,
        pub ai_canonname: *mut char,
        pub ai_addr: *mut sockaddr,
        pub ai_next: *mut addrinfo,
    }
    struct pollfd {
        pub fd: usize,
        pub events: i16,
        pub revents: i16,
    }

    fn WSAStartup(version: u16, data: *mut WSADATA) i32;
    fn WSAGetLastError() i32;
    fn WSASetLastError(e: i32);
    fn WSASocketW(af: i32, kind: i32, protocol: i32, info: *mut void, group: u32, flags: u32) usize;
    fn closesocket(s: usize) i32;
    // `arg` is a `u_long *`: a 4-byte unsigned long, which no Super-C type spells.
    fn ioctlsocket(s: usize, cmd: i32, arg: *mut void) i32;
    fn accept(s: usize, addr: *mut sockaddr, len: *mut socklen_t) usize;
    fn bind(s: usize, addr: *const sockaddr, len: socklen_t) i32;
    fn listen(s: usize, backlog: i32) i32;
    fn connect(s: usize, addr: *const sockaddr, len: socklen_t) i32;
    fn getsockname(s: usize, addr: *mut sockaddr, len: *mut socklen_t) i32;
    fn getsockopt(s: usize, level: i32, name: i32, val: *mut void, len: *mut socklen_t) i32;
    fn setsockopt(s: usize, level: i32, name: i32, val: *const void, len: socklen_t) i32;
    fn recv(s: usize, buf: *mut void, n: i32, flags: i32) i32;
    fn send(s: usize, buf: *const void, n: i32, flags: i32) i32;
    fn sendto(s: usize, buf: *const void, n: i32, flags: i32, addr: *const sockaddr, len: socklen_t) i32;
    fn recvfrom(s: usize, buf: *mut void, n: i32, flags: i32, addr: *mut sockaddr, len: *mut socklen_t) i32;
    fn WSAPoll(fds: *mut pollfd, nfds: u32, timeout_ms: i32) i32;
    fn getaddrinfo(node: *const char, service: *const char, hints: *const addrinfo, res: *mut *mut addrinfo) i32;
    fn freeaddrinfo(ai: *mut addrinfo);

    const POLLERR: i16 = 0x0001;
    const POLLHUP: i16 = 0x0002;
    const POLLNVAL: i16 = 0x0004;
    const POLLWRNORM: i16 = 0x0010;
    const POLLRDNORM: i16 = 0x0100;
    const POLLRDBAND: i16 = 0x0200;

    const WSAEINTR: i32 = 10004;
    const WSAEMFILE: i32 = 10024;
    const WSAEWOULDBLOCK: i32 = 10035;
    const WSAEINPROGRESS: i32 = 10036;
    const WSAENOTSOCK: i32 = 10038;
    const WSAEHOSTUNREACH: i32 = 10065;
    const AF_UNSPEC: i32 = 0;
    const AF_INET: i32 = 2;
    const AF_INET6: i32 = 23;
    const SOCK_STREAM: i32 = 1;
    const SOCK_DGRAM: i32 = 2;
    const IPPROTO_TCP: i32 = 6;
    const TCP_NODELAY: i32 = 1;
    const SOL_SOCKET: i32 = 0xFFFF;
    const SO_EXCLUSIVEADDRUSE: i32 = -5;
    const SO_ERROR: i32 = 0x1007;
    const SO_TYPE: i32 = 0x1008;
    const AI_PASSIVE: i32 = 1;
    const FIONBIO: u32 = 0x8004667E;
    const WSA_FLAG_OVERLAPPED: u32 = 0x1;
    const WSA_FLAG_NO_HANDLE_INHERIT: u32 = 0x80;
    const INADDR_LOOPBACK: u32 = 0x7F000001;
    const INVALID_SOCKET: usize = 0xFFFFFFFFFFFFFFFF;
    const SOCKET_ERROR: i32 = -1;
}

@platform(windows)
extern "C" "windows.h" {
    @import("CRITICAL_SECTION")
    @layout(40, 8)
    type CRITICAL_SECTION;
    fn InitializeCriticalSection(cs: *mut CRITICAL_SECTION);
    fn DeleteCriticalSection(cs: *mut CRITICAL_SECTION);
    fn EnterCriticalSection(cs: *mut CRITICAL_SECTION);
    fn LeaveCriticalSection(cs: *mut CRITICAL_SECTION);
    fn SetHandleInformation(h: *mut void, mask: u32, flags: u32) i32;
    fn Sleep(ms: u32);
    const HANDLE_FLAG_INHERIT: u32 = 0x1;
}

// ---- errors ----------------------------------------------------------------------------------------------

@platform(windows)
fn last_err() i32 {
    return unsafe WSAGetLastError();
}

@platform(!windows)
fn last_err() i32 {
    return errno::errno();
}

// Put a captured error back after cleanup. Winsock resets the last error on any SUCCESSFUL call, so a
// closesocket() or freeaddrinfo() between a failure and the caller reading sc_io_errno() erases it, which
// turns "address in use" into "code 0, kind Other". Every failure path therefore captures the error before
// it tidies up and restores it just before it returns.
@platform(windows)
fn set_err(e: i32) {
    unsafe WSASetLastError(e);
}

@platform(macos | ios | linux | android)
fn set_err(e: i32) {
    errno::set_errno(e);
}

/// The raw errno (the WSA error code on Windows) of the last failing call, so a failure can say which one
/// it was.
pub fn sc_io_errno() i32 {
    return last_err();
}

/// Did the last call fail only for want of readiness (or a signal)? Check it immediately after a -1 return.
@platform(windows)
pub fn sc_io_would_block() i32 {
    let e = last_err();
    return (e == WSAEWOULDBLOCK || e == WSAEINPROGRESS || e == WSAEINTR) as i32;
}

/// Did the last call fail only for want of readiness (or a signal)? Check it immediately after a -1 return.
@platform(!windows)
pub fn sc_io_would_block() i32 {
    let e = last_err();
    return (e == EAGAIN || e == EWOULDBLOCK || e == EINPROGRESS || e == EINTR) as i32;
}

// ---- descriptors -----------------------------------------------------------------------------------------

/// Put `fd` in non-blocking mode; 0 or -1.
@platform(windows)
pub unsafe fn sc_io_set_nonblocking(fd: i32) i32 {
    let mut on: u32 = 1;
    return if unsafe ioctlsocket(sock_of(fd), FIONBIO as i32, &mut on) == 0 {
        0
    } else {
        -1
    };
}

/// Put `fd` in non-blocking mode; 0 or -1.
@platform(!windows)
pub unsafe fn sc_io_set_nonblocking(fd: i32) i32 {
    let fl = unsafe fcntl::fcntl(fd, F_GETFL, 0);
    if fl < 0 {
        return -1;
    }
    return unsafe fcntl::fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

/// Close a socket; 0 or -1.
@platform(windows)
pub unsafe fn sc_io_close(fd: i32) i32 {
    return unsafe closesocket(sock_of(fd));
}

/// close(2); 0 or -1.
@platform(!windows)
pub unsafe fn sc_io_close(fd: i32) i32 {
    return unsafe unistd::close(fd);
}

/// recv on a socket: bytes read, 0 at EOF, -1 and the error (see sc_io_would_block).
@platform(windows)
pub unsafe fn sc_io_read(fd: i32, buf: *mut void, n: usize) isize {
    return (unsafe recv(sock_of(fd), buf, n as i32, 0)) as isize;
}

/// read(2): bytes read, 0 at EOF, -1 and errno (see sc_io_would_block).
@platform(!windows)
pub unsafe fn sc_io_read(fd: i32, buf: *mut void, n: usize) isize {
    return unsafe unistd::read(fd, buf, n);
}

/// send on a socket: bytes written, -1 and the error.
@platform(windows)
pub unsafe fn sc_io_write(fd: i32, buf: *const void, n: usize) isize {
    return (unsafe send(sock_of(fd), buf, n as i32, 0)) as isize;
}

/// write(2): bytes written, -1 and errno.
@platform(!windows)
pub unsafe fn sc_io_write(fd: i32, buf: *const void, n: usize) isize {
    return unsafe unistd::write(fd, buf, n);
}

// ---- readiness poller ------------------------------------------------------------------------------------
//
// The interface is one-shot and mask-based. `sc_io_set` adds the `want` bits (RD / WR) to the OS interest
// in `fd`; a bit that fires is consumed (the backend disarms it) and reported once through `sc_io_wait` as
// a (fd, ready, dropped) triple. `dropped` names the interest bits the backend no longer holds after that
// event: on epoll a one-shot registration disables the whole descriptor, so both bits are dropped by
// either; kqueue and select drop only the one that fired. The reactor owns the per-descriptor state and
// arms again what it still needs. The descriptor number is the identity: no cookie crosses this boundary.
//
// Registration may come from any thread; only the reactor calls `sc_io_wait` and `sc_io_free`;
// `sc_io_wake` may come from any thread. Interests are never removed one by one: a one-shot that fires is
// gone, a descriptor closed is gone, and the poller's release drops the rest.

// kqueue (macOS/iOS) or io_uring/epoll (Linux/Android) plus a wake channel whose read end stays registered:
// a write to it makes sc_io_wait return. The channel is a pipe on macOS and one eventfd (both ends) on Linux.
@platform(macos | ios)
struct Poller {
    pub q: i32,
    pub wake: [i32; 2],
    // Atomic 0/1: coalesces concurrent `sc_io_wake` calls so only one write hits the wake pipe until
    // `sc_io_wait` drains it.
    pub wake_pending: i32,
}

@platform(linux | android)
@ordered
struct Poller {
    pub q: i32,
    pub wake: [i32; 2],
    // Atomic 0/1: coalesces concurrent `sc_io_wake` calls so only one write hits the wake eventfd until
    // `sc_io_wait` drains it.
    pub wake_pending: i32,
    // 1 when backed by io_uring, 0 when backed by epoll.
    pub use_uring: i32,
    // io_uring: whether the one-shot wake eventfd POLL_ADD SQE is currently armed in the kernel.
    pub wake_armed: i32,
    // io_uring: lightweight spinlock serializing SQ tail updates between `sc_io_wait_batch` and `sc_io_set`.
    pub sq_lock: i32,
    // epoll fallback: per descriptor, the bits registered since its last delivered event. Zero pages until
    // touched. Null when using io_uring.
    pub want: *mut u8,
    // io_uring: per-fd close generation counter bumped by `sc_io_forget` so stale CQEs from a closed fd are
    // dropped even if they were already posted before `close`. Zero pages until touched. Null on epoll.
    pub gens: *mut u32,
    pub ring_ptr: *mut void,
    pub ring_sz: usize,
    pub sqes: *mut IoUringSqe,
    pub sqe_sz: usize,
    pub sq_head: *mut u32,
    pub sq_tail: *mut u32,
    pub sq_array: *mut u32,
    pub sq_mask: u32,
    pub sq_entries: u32,
    pub cq_head: *mut u32,
    pub cq_tail: *mut u32,
    pub cqes: *mut IoUringCqe,
    pub cq_mask: u32,
}

@platform(linux | android)
unsafe fn uring_lock(p: *mut Poller) {
    while !unsafe atomic::cas_i32(&mut (*p).sq_lock, 0, 1, false, 1, 0) {
        sc_runtime::sc_rt_cpu_relax();
    }
}

@platform(linux | android)
unsafe fn uring_unlock(p: *mut Poller) {
    unsafe atomic::store_i32(&mut (*p).sq_lock, 0, 2);
}

@platform(linux | android)
unsafe fn uring_enter(ring_fd: i32, to_submit: u32, min_complete: u32, flags: u32, arg: *const void, sz: usize) i32 {
    return (unsafe syscall(
        SYS_IO_URING_ENTER,
        ring_fd as stdlib::c_long,
        to_submit as stdlib::c_long,
        min_complete as stdlib::c_long,
        flags as stdlib::c_long,
        arg,
        sz,
    )) as i32;
}

// Push one POLL_ADD SQE while `sq_lock` is held. Returns 1 if queued, 0 if the SQ ring is full.
@platform(linux | android)
unsafe fn uring_push_poll_locked(p: *mut Poller, fd: i32, poll_mask: u32, user_data: u64) u32 {
    unsafe {
        let tail = atomic::load_u32((*p).sq_tail, 0);
        let head = atomic::load_u32((*p).sq_head, 1);
        if tail - head >= (*p).sq_entries {
            return 0;
        }
        let idx = tail & (*p).sq_mask;
        let sqe = (*p).sqes + idx as usize;
        *sqe = IoUringSqe {
            opcode: IORING_OP_POLL_ADD,
            flags: 0,
            ioprio: 0,
            fd: fd,
            off: 0,
            addr: 0,
            len: 0,
            op_flags: poll_mask,
            user_data: user_data,
            pad: [0u64; 3],
        };
        *((*p).sq_array + idx as usize) = idx;
        atomic::store_u32((*p).sq_tail, tail + 1, 2);
        return 1;
    }
}

// Push one POLL_REMOVE SQE targeting `target_ud` while `sq_lock` is held. Cancelling armed POLL_ADD
// requests on close is required so io_uring releases its kernel `struct file` reference (otherwise a
// closed socket stays open and never sends TCP FIN until the ring is destroyed).
@platform(linux | android)
unsafe fn uring_push_poll_remove_locked(p: *mut Poller, target_ud: u64) u32 {
    unsafe {
        let tail = atomic::load_u32((*p).sq_tail, 0);
        let head = atomic::load_u32((*p).sq_head, 1);
        if tail - head >= (*p).sq_entries {
            return 0;
        }
        let idx = tail & (*p).sq_mask;
        let sqe = (*p).sqes + idx as usize;
        *sqe = IoUringSqe {
            opcode: IORING_OP_POLL_REMOVE,
            flags: 0,
            ioprio: 0,
            fd: -1,
            off: 0,
            addr: target_ud,
            len: 0,
            op_flags: 0,
            user_data: URING_CANCEL_TAG,
            pad: [0u64; 3],
        };
        *((*p).sq_array + idx as usize) = idx;
        atomic::store_u32((*p).sq_tail, tail + 1, 2);
        return 1;
    }
}

// Try to initialize io_uring on `p` with wake eventfd `w`. Returns true on success (setting `use_uring = 1`).
@platform(linux | android)
unsafe fn uring_init(p: *mut Poller, w: i32) bool {
    unsafe {
        if stdlib::getenv("SC_IO_NO_URING") != null {
            return false;
        }
        let mut params = zeroed::<IoUringParams>();
        params.flags = IORING_SETUP_CQSIZE;
        params.cq_entries = URING_CQ_ENTRIES;
        let ring_fd = syscall(
            SYS_IO_URING_SETUP,
            URING_SQ_ENTRIES as stdlib::c_long,
            (&mut params) as *mut IoUringParams,
        ) as i32;
        if ring_fd < 0 {
            return false;
        }
        if (params.features & IORING_FEAT_SINGLE_MMAP) == 0 || (params.features & IORING_FEAT_EXT_ARG) == 0 {
            unistd::close(ring_fd);
            return false;
        }
        let sq_sz = params.sq_off.array as usize + params.sq_entries as usize * sizeof(u32);
        let cq_sz = params.cq_off.cqes as usize + params.cq_entries as usize * sizeof(IoUringCqe);
        let ring_sz = if sq_sz > cq_sz {
            sq_sz
        } else {
            cq_sz
        };
        let ring_ptr = mmap(
            null,
            ring_sz,
            PROT_READ | PROT_WRITE,
            MAP_SHARED | MAP_POPULATE,
            ring_fd,
            IORING_OFF_SQ_RING,
        );
        if ring_ptr == null || ring_ptr as usize == ~0usize {
            unistd::close(ring_fd);
            return false;
        }
        let sqe_sz = params.sq_entries as usize * sizeof(IoUringSqe);
        let sqes_raw = mmap(null, sqe_sz, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, ring_fd, IORING_OFF_SQES);
        if sqes_raw == null || sqes_raw as usize == ~0usize {
            let _ = munmap(ring_ptr, ring_sz);
            unistd::close(ring_fd);
            return false;
        }
        let gens = stdlib::calloc(FD_CAP, sizeof(u32)) as *mut u32;
        let want = stdlib::calloc(FD_CAP, 1) as *mut u8;
        if gens == null || want == null {
            stdlib::free(gens);
            stdlib::free(want);
            let _ = munmap(sqes_raw, sqe_sz);
            let _ = munmap(ring_ptr, ring_sz);
            unistd::close(ring_fd);
            return false;
        }
        let base = ring_ptr as *mut u8;
        (*p).q = ring_fd;
        (*p).wake = [w, w];
        (*p).use_uring = 1;
        (*p).want = want;
        (*p).gens = gens;
        (*p).ring_ptr = ring_ptr;
        (*p).ring_sz = ring_sz;
        (*p).sqes = sqes_raw as *mut IoUringSqe;
        (*p).sqe_sz = sqe_sz;
        (*p).sq_head = (base + params.sq_off.head as usize) as *mut u32;
        (*p).sq_tail = (base + params.sq_off.tail as usize) as *mut u32;
        (*p).sq_array = (base + params.sq_off.array as usize) as *mut u32;
        (*p).sq_mask = *((base + params.sq_off.ring_mask as usize) as *const u32);
        (*p).sq_entries = *((base + params.sq_off.ring_entries as usize) as *const u32);
        (*p).cq_head = (base + params.cq_off.head as usize) as *mut u32;
        (*p).cq_tail = (base + params.cq_off.tail as usize) as *mut u32;
        (*p).cqes = (base + params.cq_off.cqes as usize) as *mut IoUringCqe;
        (*p).cq_mask = *((base + params.cq_off.ring_mask as usize) as *const u32);
        // Arm the initial wake eventfd poll.
        if uring_push_poll_locked(p, w, POLL_IN_U32, URING_WAKE_TAG) != 1 || uring_enter(ring_fd, 1, 0, 0, null, 0) < 0 {
            let _ = munmap(sqes_raw, sqe_sz);
            let _ = munmap(ring_ptr, ring_sz);
            stdlib::free(gens);
            stdlib::free(want);
            unistd::close(ring_fd);
            (*p).use_uring = 0;
            (*p).want = null;
            (*p).gens = null;
            (*p).ring_ptr = null;
            (*p).sqes = null;
            return false;
        }
        (*p).wake_armed = 1;
        return true;
    }
}

// Harvest up to `lim` ready CQEs directly from userspace shared memory. Sets `*saw_wake = true` if a wake CQE
// was drained.
@platform(linux | android)
unsafe fn uring_harvest(p: *mut Poller, out: *mut i32, lim: i32, saw_wake: &mut bool) i32 {
    let mut k: usize = 0;
    let lim_u = if lim < 0 {
        0usize
    } else {
        lim as usize
    };
    unsafe {
        let mut head = atomic::load_u32((*p).cq_head, 0);
        let tail = atomic::load_u32((*p).cq_tail, 1);
        let mask = (*p).cq_mask;
        while head != tail && k < lim_u {
            let cqe = *((*p).cqes + (head & mask) as usize);
            head = head + 1;
            if cqe.user_data == URING_WAKE_TAG {
                drain((*p).wake[0]);
                (*p).wake_armed = 0;
                atomic::store_i32(&mut (*p).wake_pending, 0, 4);
                *saw_wake = true;
                continue;
            }
            if cqe.user_data == URING_CANCEL_TAG {
                continue;
            }
            let fd = (cqe.user_data & 0xFFFFFF) as i32;
            let dir = (cqe.user_data >> 24 & 0x3) as i32;
            let gen = (cqe.user_data >> 32) as u32;
            if fd < 0 || fd as usize >= FD_CAP {
                continue;
            }
            if gen != atomic::load_u32((*p).gens + fd as usize, 4) {
                continue;
            }
            if cqe.res < 0 {
                out[3 * k] = fd;
                out[3 * k + 1] = ERR;
                out[3 * k + 2] = dir;
                k = k + 1;
                continue;
            }
            let ev = cqe.res as u32;
            if (ev & POLL_NVAL_U32) != 0 {
                out[3 * k] = fd;
                out[3 * k + 1] = ERR;
                out[3 * k + 2] = dir;
                k = k + 1;
                continue;
            }
            let mut ready = 0;
            if (ev & (POLL_IN_U32 | POLL_RDHUP_U32)) != 0 {
                ready = ready | RD;
            }
            if (ev & POLL_OUT_U32) != 0 {
                ready = ready | WR;
            }
            if (ev & (POLL_ERR_U32 | POLL_HUP_U32)) != 0 {
                ready = RD | WR;
            }
            if ready == 0 {
                ready = dir;
            }
            out[3 * k] = fd;
            out[3 * k + 1] = ready;
            out[3 * k + 2] = dir;
            k = k + 1;
        }
        atomic::store_u32((*p).cq_head, head, 2);
    }
    return k as i32;
}

// No socket or poller descriptor leaks into a spawned child: a child that holds a listening socket keeps
// the port bound after the parent closes it. Linux and Windows set this at creation; macOS has no creation
// flag, so it sets it right after, which leaves a window only against a spawn on another thread.
@platform(macos | ios)
fn cloexec(fd: i32) {
    if fd >= 0 {
        let _ = unsafe fcntl::fcntl(fd, F_SETFD, FD_CLOEXEC);
    }
}

/// A poller with its own wake channel, or null. Only the reactor thread may call `wait` and `free`; `set`
/// and `wake` may come from any thread.
@platform(macos | ios)
pub unsafe fn sc_io_new() *mut void {
    unsafe {
        let p = stdlib::calloc(1, sizeof(Poller)) as *mut Poller;
        if p == null {
            return null;
        }
        let q = kqueue();
        if q < 0 {
            stdlib::free(p);
            return null;
        }
        cloexec(q);
        let mut w: [i32; 2] = [-1, -1];
        if unistd::pipe(&mut w[0]) != 0 {
            unistd::close(q);
            stdlib::free(p);
            return null;
        }
        cloexec(w[0]);
        cloexec(w[1]);
        sc_io_set_nonblocking(w[0]);
        sc_io_set_nonblocking(w[1]);
        (*p).q = q;
        (*p).wake = w;
        // The wake pipe stays registered level-triggered; the wait loop recognizes it by descriptor.
        let kev = kevent { ident: w[0] as usize, filter: EVFILT_READ, flags: EV_ADD };
        if kevent_call(q, &kev, 1, null, 0, null) != 0 {
            sc_io_free(p);
            return null;
        }
        return p;
    }
}

/// A poller with its own wake channel, or null. Only the reactor thread may call `wait` and `free`; `set`
/// and `wake` may come from any thread.
@platform(linux | android)
pub unsafe fn sc_io_new() *mut void {
    unsafe {
        let p = stdlib::calloc(1, sizeof(Poller)) as *mut Poller;
        if p == null {
            return null;
        }
        let w = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
        if w < 0 {
            stdlib::free(p);
            return null;
        }
        if uring_init(p, w) {
            return p;
        }
        let want = stdlib::calloc(FD_CAP, 1) as *mut u8;
        if want == null {
            unistd::close(w);
            stdlib::free(p);
            return null;
        }
        let q = epoll_create1(EPOLL_CLOEXEC);
        if q < 0 {
            stdlib::free(want);
            unistd::close(w);
            stdlib::free(p);
            return null;
        }
        (*p).q = q;
        (*p).wake = [w, w];
        (*p).want = want;
        // The wake eventfd stays registered level-triggered; the wait loop recognizes it by descriptor.
        let mut ev = epoll_event { events: EPOLLIN, data: epoll_data { fd: w } };
        if epoll_ctl(q, EPOLL_CTL_ADD, w, &mut ev) != 0 {
            sc_io_free(p);
            return null;
        }
        return p;
    }
}

/// Destroy a poller from sc_io_new; null is ignored.
@platform(macos | ios)
pub unsafe fn sc_io_free(ptr: *mut void) {
    let p = ptr as *mut Poller;
    if p == null {
        return;
    }
    unsafe {
        unistd::close((*p).wake[0]);
        if (*p).wake[1] != (*p).wake[0] {
            unistd::close((*p).wake[1]);
        }
        unistd::close((*p).q);
        stdlib::free(p);
    }
}

/// Destroy a poller from sc_io_new; null is ignored.
@platform(linux | android)
pub unsafe fn sc_io_free(ptr: *mut void) {
    let p = ptr as *mut Poller;
    if p == null {
        return;
    }
    unsafe {
        if (*p).use_uring != 0 {
            if (*p).sqes != null {
                let _ = munmap((*p).sqes, (*p).sqe_sz);
            }
            if (*p).ring_ptr != null {
                let _ = munmap((*p).ring_ptr, (*p).ring_sz);
            }
            stdlib::free((*p).gens);
            stdlib::free((*p).want);
        } else {
            stdlib::free((*p).want);
        }
        unistd::close((*p).wake[0]);
        unistd::close((*p).q);
        stdlib::free(p);
    }
}

/// Add the ONE-SHOT `want` bits to the interest in `fd`; `known` says the backend still holds a
/// registration for `fd` (epoll keeps a fired one, disabled). 0 on success, 1 when the descriptor cannot
/// be polled and is always ready, -1 with errno on failure. Callable from any thread.
@platform(macos | ios)
pub unsafe fn sc_io_set(ptr: *mut void, fd: i32, want: i32, _known: i32) i32 {
    let p = unsafe *(ptr as *const Poller);
    // A number that names the poller's own descriptors is a closed file's, taken by a poller created after
    // the close. Registered, the wake pipe's read end would become one-shot and every later wake would be
    // lost: refused, so the wait settles as not ready, the answer a closed descriptor gets.
    if fd == p.q || fd == p.wake[0] || fd == p.wake[1] {
        return -1;
    }
    // Read and write are separate knotes: add what is wanted (EV_ADD on an existing knote refreshes it, so
    // a descriptor reused under the reactor is registered afresh). With no event list, a change that fails
    // makes the call fail with its errno, and nothing pending is drained.
    let mut ch = unsafe zeroed::<[kevent; 2]>();
    let mut n: usize = 0;
    if (want & RD) != 0 {
        ch[0] = kevent { ident: fd as usize, filter: EVFILT_READ, flags: EV_ADD | EV_ONESHOT };
        n = 1;
    }
    if (want & WR) != 0 {
        unsafe ch[n] = kevent { ident: fd as usize, filter: EVFILT_WRITE, flags: EV_ADD | EV_ONESHOT };
        n = n + 1;
    }
    if n == 0 {
        return 0;
    }
    return if unsafe kevent_call(p.q, &ch[0], n as i32, null, 0, null) < 0 {
        -1
    } else {
        0
    };
}

/// Drop any remembered backend state for `fd` after close(2): kqueue removes knotes on close itself.
@platform(macos | ios)
pub unsafe fn sc_io_forget(_ptr: *mut void, _fd: i32) {}

/// Whether `fd` collides with the poller's own internal descriptors (the kqueue or wake pipe).
@platform(macos | ios)
pub unsafe fn sc_io_is_internal(ptr: *mut void, fd: i32) bool {
    let p = unsafe *(ptr as *const Poller);
    return fd == p.q || fd == p.wake[0] || fd == p.wake[1];
}

/// Whether `fd` collides with the poller's own internal descriptors (the ring/epoll or wake eventfd).
@platform(linux | android)
pub unsafe fn sc_io_is_internal(ptr: *mut void, fd: i32) bool {
    let p = unsafe *(ptr as *const Poller);
    return fd == p.q || fd == p.wake[0];
}

/// WASI has no poller.
@platform(wasm)
pub unsafe fn sc_io_is_internal(_ptr: *mut void, _fd: i32) bool {
    return false;
}

/// Add the ONE-SHOT `want` bits to the interest in `fd`; `known` says the backend still holds a
/// registration for `fd` (epoll keeps a fired one, disabled). 0 on success, 1 when the descriptor cannot
/// be polled and is always ready, -1 with errno on failure. Callable from any thread.
@platform(linux | android)
pub unsafe fn sc_io_set(ptr: *mut void, fd: i32, want: i32, known: i32) i32 {
    let pm = ptr as *mut Poller;
    let p = unsafe *pm;
    // A number that names the poller's own descriptors is a closed file's (see the macOS backend).
    if fd == p.q || fd == p.wake[0] {
        return -1;
    }
    if fd < 0 || fd as usize >= FD_CAP {
        errno::set_errno(EMFILE);
        return -1;
    }
    if p.use_uring != 0 {
        let gen = unsafe atomic::load_u32(p.gens + fd as usize, 4);
        let mut pushed: u32 = 0;
        unsafe uring_lock(pm);
        if (want & RD) != 0 {
            let ud = fd as u64 | RD as u64 << 24 | gen as u64 << 32;
            if unsafe uring_push_poll_locked(pm, fd, POLL_IN_U32 | POLL_RDHUP_U32, ud) == 1 {
                let _ = unsafe atomic::or_u8(p.want + fd as usize, RD as u8, 4);
                pushed = pushed + 1;
            }
        }
        if (want & WR) != 0 {
            let ud = fd as u64 | WR as u64 << 24 | gen as u64 << 32;
            if unsafe uring_push_poll_locked(pm, fd, POLL_OUT_U32, ud) == 1 {
                let _ = unsafe atomic::or_u8(p.want + fd as usize, WR as u8, 4);
                pushed = pushed + 1;
            }
        }
        unsafe uring_unlock(pm);
        if pushed == 0 {
            return if (want & (RD | WR)) == 0 {
                0
            } else {
                -1
            };
        }
        return if unsafe uring_enter(p.q, pushed, 0, 0, null, 0) < 0 {
            -1
        } else {
            0
        };
    }
    // One registration per descriptor carries both directions, and a modification replaces its mask: a
    // registration that left out the other direction would drop that direction's interest, and its event
    // if still queued, with nothing to tell the reactor. So each call registers the union of the bits
    // registered since the descriptor's last event (`want`, cleared when sc_io_wait reports it), and
    // registers again while another thread added bits after it read the union: the last registration then
    // holds every bit, and the loop ends within one pass per bit. A one-shot registration that fired is
    // disabled, not gone, so it is modified rather than added; a descriptor closed and reused under the
    // reactor has no registration any more (ENOENT), and the fresh add takes over. EPERM is a descriptor
    // epoll cannot watch (a regular file): it is always ready, which is what 1 tells the reactor.
    let u = unsafe (p.want + fd as usize);
    let mut m = (unsafe atomic::or_u8(u, want as u8, 4) | want as u8) as i32;
    let mut kn = known != 0;
    loop {
        let mut events = EPOLLONESHOT;
        if (m & RD) != 0 {
            events = events | EPOLLIN;
        }
        if (m & WR) != 0 {
            events = events | EPOLLOUT;
        }
        let mut ev = epoll_event { events: events, data: epoll_data { fd: fd } };
        let mut rc = 0;
        if kn && unsafe epoll_ctl(p.q, EPOLL_CTL_MOD, fd, &mut ev) == 0 {
            rc = 0;
        } else if kn && errno::errno() != ENOENT {
            rc = unwatchable_or_failed();
        } else if unsafe epoll_ctl(p.q, EPOLL_CTL_ADD, fd, &mut ev) == 0 {
            rc = 0;
        } else if errno::errno() == EEXIST {
            rc = if unsafe epoll_ctl(p.q, EPOLL_CTL_MOD, fd, &mut ev) == 0 {
                0
            } else {
                -1
            };
        } else {
            rc = unwatchable_or_failed();
        }
        let now = (unsafe atomic::load_u8(u, 4)) as i32;
        if rc != 0 || (now & ~m) == 0 {
            return rc;
        }
        m = m | now;
        kn = true;
    }
}

/// Clear the remembered interest mask (epoll) or bump close generation (io_uring) for `fd` after close(2),
/// so a new descriptor reusing the number does not inherit stale state or queued CQEs. Caller must exclude
/// concurrent registrations.
@platform(linux | android)
pub unsafe fn sc_io_forget(ptr: *mut void, fd: i32) {
    if ptr == null || fd < 0 || fd as usize >= FD_CAP {
        return;
    }
    let pm = ptr as *mut Poller;
    let p = unsafe *pm;
    if p.use_uring != 0 {
        let old_gen = unsafe atomic::add_u32(unsafe (p.gens + fd as usize), 1, 4);
        let armed = unsafe atomic::swap_u8(unsafe (p.want + fd as usize), 0, 4);
        if armed != 0 {
            unsafe uring_lock(pm);
            let mut pushed: u32 = 0;
            if (armed & RD as u8) != 0 {
                let ud = fd as u64 | RD as u64 << 24 | old_gen as u64 << 32;
                pushed = pushed + unsafe uring_push_poll_remove_locked(pm, ud);
            }
            if (armed & WR as u8) != 0 {
                let ud = fd as u64 | WR as u64 << 24 | old_gen as u64 << 32;
                pushed = pushed + unsafe uring_push_poll_remove_locked(pm, ud);
            }
            let pending = unsafe atomic::load_u32((*pm).sq_tail, 0) - unsafe atomic::load_u32((*pm).sq_head, 1);
            unsafe uring_unlock(pm);
            if pushed > 0 {
                let _ = unsafe uring_enter(p.q, pending, 0, 0, null, 0);
                unsafe sc_io_wake(ptr);
            }
        }
    } else {
        unsafe atomic::store_u8(unsafe (p.want + fd as usize), 0, 4);
    }
}

// The answer to a failed epoll_ctl: 1 for a descriptor epoll cannot watch (always ready), else -1.
@platform(linux | android)
fn unwatchable_or_failed() i32 {
    return if errno::errno() == EPERM {
        1
    } else {
        -1
    };
}

/// Interrupt a concurrent sc_io_wait; null is ignored. Callable from any thread.
@platform(macos | ios | linux | android)
pub unsafe fn sc_io_wake(ptr: *mut void) {
    let p = ptr as *mut Poller;
    if p == null {
        return;
    }
    if !unsafe atomic::cas_i32(&mut (*p).wake_pending, 0, 1, false, 4, 0) {
        return;
    }
    // Eight bytes: an eventfd takes exactly a u64 counter increment, and a pipe takes any length. A failed
    // write is a full pipe, so a wake is already pending.
    let one: u64 = 1;
    let _ = unsafe unistd::write((*p).wake[1], &one, 8);
}

/// Submit up to `EV_MAX` one-shot registrations and block up to `timeout_ms` (-1 = forever) in one
/// `kevent` syscall, collecting up to `max` events into `out` (three `i32` each). Registration errors are
/// reported with `ERR` in `ready` and the failed direction bit in `dropped`.
@platform(macos | ios)
pub unsafe fn sc_io_wait_batch(
    ptr: *mut void,
    ch_fds: *const i32,
    ch_dirs: *const i32,
    nch: i32,
    out: *mut i32,
    max: i32,
    timeout_ms: i32,
) i32 {
    let pm = ptr as *mut Poller;
    let p = unsafe *pm;
    let lim = if max > EV_MAX {
        EV_MAX
    } else {
        max
    };
    let mut ch = Uninit::<[kevent; EV_MAX as usize]> { none: 0 };
    let mut nchanges: i32 = 0;
    if nch > 0 {
        let mut i: usize = 0;
        let limit = if nch > EV_MAX {
            EV_MAX as usize
        } else {
            nch as usize
        };
        while i < limit {
            let fd = unsafe ch_fds[i];
            let dir = unsafe ch_dirs[i];
            let filt = if dir == WR {
                EVFILT_WRITE
            } else {
                EVFILT_READ
            };
            unsafe ch.value[i] = kevent { ident: fd as usize, filter: filt, flags: EV_ADD | EV_ONESHOT };
            i = i + 1;
        }
        nchanges = limit as i32;
    }
    let mut evs = Uninit::<[kevent; EV_MAX as usize]> { none: 0 };
    let ts = timespec { tv_sec: timeout_ms / 1000, tv_nsec: (timeout_ms % 1000) as i64 * 1000000 };
    let tp: *const timespec = if timeout_ms >= 0 {
        &ts
    } else {
        null
    };
    let ch_ptr: *const kevent = if nchanges > 0 {
        &ch.value[0]
    } else {
        null
    };
    let n = unsafe kevent_call(p.q, ch_ptr, nchanges, &mut evs.value[0], lim, tp);
    if n < 0 {
        return if errno::errno() == EINTR {
            0
        } else {
            -1
        };
    }
    let mut k: usize = 0;
    for i in 0..n as usize {
        let e = unsafe evs.value[i];
        let fd = e.ident as i32;
        if fd == p.wake[0] {
            drain(fd);
            unsafe atomic::store_i32(&mut (*pm).wake_pending, 0, 4);
            continue;
        }
        let dropped = if e.filter == EVFILT_WRITE {
            WR
        } else {
            RD
        };
        if (e.flags & EV_ERROR) != 0 {
            if e.data == 0 {
                continue;
            }
            unsafe {
                out[3 * k] = fd;
                out[3 * k + 1] = ERR;
                out[3 * k + 2] = dropped;
            }
            k = k + 1;
            continue;
        }
        let mut ready = dropped;
        if (e.flags & EV_EOF) != 0 {
            ready = RD | WR;
        }
        unsafe {
            out[3 * k] = fd;
            out[3 * k + 1] = ready;
            out[3 * k + 2] = dropped;
        }
        k = k + 1;
    }
    return k as i32;
}

/// Submit up to `EV_MAX` one-shot registrations and block up to `timeout_ms` (-1 = forever) in one
/// `io_uring_enter` syscall (or epoll fallback), collecting up to `max` events into `out` (three `i32` each).
@platform(linux | android)
pub unsafe fn sc_io_wait_batch(
    ptr: *mut void,
    ch_fds: *const i32,
    ch_dirs: *const i32,
    nch: i32,
    out: *mut i32,
    max: i32,
    timeout_ms: i32,
) i32 {
    let pm = ptr as *mut Poller;
    let lim = if max > EV_MAX {
        EV_MAX
    } else {
        max
    };
    if unsafe (*pm).use_uring != 0 {
        let mut err_k: usize = 0;
        let mut to_submit: u32 = 0;
        unsafe uring_lock(pm);
        if unsafe (*pm).wake_armed == 0 && unsafe uring_push_poll_locked(pm, (*pm).wake[0], POLL_IN_U32, URING_WAKE_TAG) == 1 {
            unsafe (*pm).wake_armed = 1;
            to_submit = to_submit + 1;
        }
        if nch > 0 {
            let limit = if nch > EV_MAX {
                EV_MAX as usize
            } else {
                nch as usize
            };
            for i in 0..limit {
                let fd = unsafe ch_fds[i];
                let dir = unsafe ch_dirs[i];
                if fd < 0 || fd as usize >= FD_CAP || fd == unsafe (*pm).q || fd == unsafe (*pm).wake[0] {
                    if err_k < lim as usize {
                        unsafe {
                            out[3 * err_k] = fd;
                            out[3 * err_k + 1] = ERR;
                            out[3 * err_k + 2] = dir;
                        }
                        err_k = err_k + 1;
                    }
                    continue;
                }
                let gen = unsafe atomic::load_u32((*pm).gens + fd as usize, 4);
                let mask = if dir == WR {
                    POLL_OUT_U32
                } else {
                    POLL_IN_U32 | POLL_RDHUP_U32
                };
                let ud = fd as u64 | dir as u64 << 24 | gen as u64 << 32;
                if unsafe uring_push_poll_locked(pm, fd, mask, ud) == 1 {
                    let _ = unsafe atomic::or_u8((*pm).want + fd as usize, dir as u8, 4);
                    to_submit = to_submit + 1;
                } else if err_k < lim as usize {
                    unsafe {
                        out[3 * err_k] = fd;
                        out[3 * err_k + 1] = ERR;
                        out[3 * err_k + 2] = dir;
                    }
                    err_k = err_k + 1;
                }
            }
        }
        unsafe uring_unlock(pm);
        if timeout_ms == 0 || err_k > 0 {
            if to_submit > 0 {
                let rc = unsafe uring_enter((*pm).q, to_submit, 0, 0, null, 0);
                if rc < 0 && errno::errno() != EINTR {
                    return if err_k > 0 {
                        err_k as i32
                    } else {
                        -1
                    };
                }
            }
            let mut saw_wake = false;
            let got = unsafe uring_harvest(pm, unsafe (out + 3 * err_k), lim - err_k as i32, &mut saw_wake);
            return err_k as i32 + got;
        }
        // Check userspace CQ ring first: if completions or a wake are already ready, skip blocking enter.
        let mut saw_wake = false;
        let ready0 = unsafe uring_harvest(pm, out, lim, &mut saw_wake);
        if ready0 > 0 || saw_wake {
            if to_submit > 0 {
                let _ = unsafe uring_enter((*pm).q, to_submit, 0, 0, null, 0);
            }
            return ready0;
        }
        let rc = if timeout_ms < 0 {
            unsafe uring_enter((*pm).q, to_submit, 1, IORING_ENTER_GETEVENTS, null, 0)
        } else {
            let ts = KernelTimespec { tv_sec: timeout_ms as i64 / 1000, tv_nsec: timeout_ms as i64 % 1000 * 1000000 };
            let arg = IoUringGetEventsArg {
                sigmask: 0,
                sigmask_sz: 0,
                pad: 0,
                ts: (((&ts) as *const KernelTimespec) as usize) as u64,
            };
            unsafe uring_enter(
                (*pm).q,
                to_submit,
                1,
                IORING_ENTER_GETEVENTS | IORING_ENTER_EXT_ARG,
                (&arg) as *const IoUringGetEventsArg,
                sizeof(IoUringGetEventsArg),
            )
        };
        if rc < 0 {
            let e = errno::errno();
            if e != EINTR && e != ETIME {
                return -1;
            }
        }
        return unsafe uring_harvest(pm, out, lim, &mut saw_wake);
    }
    // epoll fallback: apply any changelist registrations, then wait if requested.
    let mut k: usize = 0;
    if nch > 0 {
        let limit = if nch > EV_MAX {
            EV_MAX as usize
        } else {
            nch as usize
        };
        for i in 0..limit {
            let fd = unsafe ch_fds[i];
            let dir = unsafe ch_dirs[i];
            let rc = unsafe sc_io_set(ptr, fd, dir, 1);
            if rc != 0 && k < lim as usize {
                unsafe {
                    out[3 * k] = fd;
                    out[3 * k + 1] = if rc > 0 {
                        dir
                    } else {
                        ERR
                    };
                    out[3 * k + 2] = dir;
                }
                k = k + 1;
            }
        }
        if k > 0 || timeout_ms == 0 {
            return k as i32;
        }
    }
    return unsafe epoll_wait_impl(ptr, out, lim, timeout_ms);
}

/// WASI fallback for `sc_io_wait_batch`: delegates straight to `sc_io_wait`.
@platform(wasm)
pub unsafe fn sc_io_wait_batch(
    ptr: *mut void,
    _ch_fds: *const i32,
    _ch_dirs: *const i32,
    _nch: i32,
    out: *mut i32,
    max: i32,
    timeout_ms: i32,
) i32 {
    return unsafe sc_io_wait(ptr, out, max, timeout_ms);
}

/// Block up to `timeout_ms` (-1 = forever) and collect up to `max` events into `out`, three `i32` each:
/// the descriptor, its ready bits (an error or hang-up sets both), and the interest bits the backend
/// dropped by reporting it. The count, 0 on timeout, -1 on error. Wake events never appear in `out`.
@platform(macos | ios | linux | android)
pub unsafe fn sc_io_wait(ptr: *mut void, out: *mut i32, max: i32, timeout_ms: i32) i32 {
    return unsafe sc_io_wait_batch(ptr, null, null, 0, out, max, timeout_ms);
}

@platform(linux | android)
unsafe fn epoll_wait_impl(ptr: *mut void, out: *mut i32, lim: i32, timeout_ms: i32) i32 {
    let p = unsafe *(ptr as *const Poller);
    let mut evs = Uninit::<[epoll_event; EV_MAX as usize]> { none: 0 };
    let n = unsafe epoll_wait(p.q, &mut evs.value[0], lim, timeout_ms);
    if n < 0 {
        return if errno::errno() == EINTR {
            0
        } else {
            -1
        };
    }
    let mut k: usize = 0;
    for i in 0..n as usize {
        let e = unsafe evs.value[i];
        let fd = e.data.fd;
        if fd == p.wake[0] {
            drain(fd);
            unsafe atomic::store_i32(&mut (*(ptr as *mut Poller)).wake_pending, 0, 4);
            continue;
        }
        // The one-shot fired and holds nothing now: the next registration starts a new union.
        unsafe atomic::store_u8(unsafe (p.want + fd as usize), 0, 4);
        let mut ready = 0;
        if (e.events & (EPOLLIN | EPOLLRDHUP)) != 0 {
            ready = ready | RD;
        }
        if (e.events & EPOLLOUT) != 0 {
            ready = ready | WR;
        }
        if (e.events & (EPOLLERR | EPOLLHUP)) != 0 {
            ready = RD | WR;
        }
        unsafe {
            out[3 * k] = fd;
            out[3 * k + 1] = ready;
            // One-shot disables the whole registration.
            out[3 * k + 2] = RD | WR;
        }
        k = k + 1;
    }
    return k as i32;
}

// Empty the non-blocking wake channel.
@platform(macos | ios | linux | android)
fn drain(fd: i32) {
    let mut buf: [u8; 64] = [0u8; 64];
    while unsafe unistd::read(fd, &mut buf[0], 64) > 0 {}
}

/// One descriptor, no poller object: what a plain thread waits on. >0 ready, 0 timed out, -1 error;
/// `timeout_ms` < 0 waits forever.
@platform(!windows)
pub unsafe fn sc_io_wait_fd(fd: i32, write: i32, timeout_ms: i32) i32 {
    let mut p = pollfd {
        fd: fd,
        events: if write != 0 {
            POLLOUT
        } else {
            POLLIN
        },
        revents: 0,
    };
    // A signal interrupts poll: wait again for what remains, so an interruption never reads as a timeout.
    let t0 = sc_runtime::sc_rt_now_ns();
    let mut left = timeout_ms;
    loop {
        let r = unsafe poll(&mut p, 1, left);
        if r >= 0 || errno::errno() != EINTR {
            return r;
        }
        if timeout_ms > 0 {
            let ms = (sc_runtime::sc_rt_now_ns() - t0) / 1000000;
            left = if ms >= timeout_ms as u64 {
                0
            } else {
                timeout_ms - ms as i32
            };
        }
    }
}

// ---- WASI: no poller object ------------------------------------------------------------------------------

// WASI preview 1 has no socket(), bind(), connect() or name resolution, and no descriptor that could wake a
// poller (no pipe, no socketpair): the socket calls and the poller object report ENOTSUP there, and only
// the single-descriptor wait (sc_io_wait_fd, over poll) works.
@platform(wasm)
fn unsupported() i32 {
    errno::set_errno(ENOTSUP);
    return -1;
}

/// Null with errno ENOTSUP: WASI has no poller.
@platform(wasm)
pub unsafe fn sc_io_new() *mut void {
    errno::set_errno(ENOTSUP);
    return null;
}

/// Nothing to destroy on WASI.
@platform(wasm)
pub unsafe fn sc_io_free(_ptr: *mut void) {}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_io_set(_ptr: *mut void, _fd: i32, _want: i32, _known: i32) i32 {
    return unsupported();
}

/// Nothing to forget on WASI.
@platform(wasm)
pub unsafe fn sc_io_forget(_ptr: *mut void, _fd: i32) {}

/// Nothing to wake on WASI.
@platform(wasm)
pub unsafe fn sc_io_wake(_ptr: *mut void) {}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_io_wait(_ptr: *mut void, _out: *mut i32, _max: i32, _timeout_ms: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_tcp_listen(_host: *const char, _port: i32, _backlog: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_tcp_port(_fd: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_tcp_accept(_lfd: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_tcp_connect(_host: *const char, _port: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_tcp_connect_result(_fd: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_udp_bind(_host: *const char, _port: i32) i32 {
    return unsupported();
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_udp_send_to(_fd: i32, _buf: *const void, _n: usize, _host: *const char, _port: i32) isize {
    return unsupported() as isize;
}

/// -1 with errno ENOTSUP.
@platform(wasm)
pub unsafe fn sc_udp_recv(_fd: i32, _buf: *mut void, _n: usize) isize {
    return unsupported() as isize;
}

// ---- Windows: WSAPoll over sockets -----------------------------------------------------------------------
//
// Windows uses WSAPoll with a dynamically grown registration table and coalesced wake socket (no FD_SETSIZE
// ceiling, no O(N^2) fd_set scans). As of Windows 10 2004 / Windows Server 2022, a failed non-blocking TCP
// connect surfaces as POLLHUP | POLLERR | POLLWRNORM in `revents`, which we report as ready in both directions
// so `sc_tcp_connect_result` reads SO_ERROR immediately.

@platform(windows)
const WIN_INIT_CAP: usize = 64;

// One registered socket with its combined one-shot interest mask (`RD`, `WR`, or `RD | WR`).
@platform(windows)
@ordered
struct Reg {
    pub s: usize,
    pub want: i32,
}

@platform(windows)
@ordered
struct WinPoller {
    pub lock: CRITICAL_SECTION,
    pub regs: *mut Reg,
    pub n: usize,
    pub cap: usize,
    // Reactor-thread-only scratch array for WSAPoll (`pfds[0]` is always `wake_r`).
    pub pfds: *mut pollfd,
    pub pfd_cap: usize,
    pub wake_r: usize, // loopback pair: Windows has no socketpair, and WSAPoll watches sockets only
    pub wake_w: usize,
    // Atomic 0/1: coalesces concurrent `sc_io_wake` calls until `sc_io_wait` drains `wake_r`.
    pub wake_pending: i32,
}

// The wake channel: connect a socket to a listener of our own on the loopback, keep both ends. The writer
// sends one byte per wake and nothing ever flows back, so under Nagle a second wake within Windows' 200 ms
// delayed-ACK window would sit in the send buffer until that ACK arrived: a reactor wake 200 ms late, on
// every wake after the first. TCP_NODELAY sends each byte at once. The read end and the write end, or
// false.
@platform(windows)
fn wake_pair() (bool, usize, usize) {
    unsafe {
        let l = open_socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
        if l == INVALID_SOCKET {
            return (false, 0, 0);
        }
        let mut a = sockaddr_in { sin_family: AF_INET as i16, sin_addr: in_addr { s_addr: htonl(INADDR_LOOPBACK) } };
        let ap = ((&mut a) as *mut sockaddr_in) as *mut sockaddr;
        let mut alen = sizeof(sockaddr_in) as socklen_t;
        if bind(l, ap, alen) != 0 || listen(l, 1) != 0 || getsockname(l, ap, &mut alen) != 0 {
            closesocket(l);
            return (false, 0, 0);
        }
        let c = open_socket(AF_INET, SOCK_STREAM, IPPROTO_TCP);
        if c == INVALID_SOCKET {
            closesocket(l);
            return (false, 0, 0);
        }
        if connect(c, ap, alen) != 0 {
            closesocket(l);
            closesocket(c);
            return (false, 0, 0);
        }
        let s = accept_socket(l);
        closesocket(l);
        if s == INVALID_SOCKET {
            closesocket(c);
            return (false, 0, 0);
        }
        sc_io_set_nonblocking(fd_of(s));
        sc_io_set_nonblocking(fd_of(c));
        no_delay(c);
        return (true, s, c);
    }
}

// Whether the handle still names a live socket.
@platform(windows)
fn sock_alive(s: usize) bool {
    let mut kind: i32 = 0;
    let mut len = sizeof(i32) as socklen_t;
    return unsafe getsockopt(s, SOL_SOCKET, SO_TYPE, &mut kind, &mut len) == 0;
}

@platform(windows)
unsafe fn reg_add(p: *mut WinPoller, s: usize, want: i32) i32 {
    unsafe {
        let n = (*p).n;
        for i in 0..n {
            if (*((*p).regs + i)).s == s {
                (*((*p).regs + i)).want = (*((*p).regs + i)).want | want;
                return 0;
            }
        }
        if n >= (*p).cap {
            let new_cap = if (*p).cap == 0 {
                WIN_INIT_CAP
            } else {
                (*p).cap * 2
            };
            let grown = stdlib::realloc((*p).regs, new_cap * sizeof(Reg)) as *mut Reg;
            if grown == null {
                WSASetLastError(WSAEMFILE);
                return -1;
            }
            (*p).regs = grown;
            (*p).cap = new_cap;
        }
        *((*p).regs + n) = Reg { s: s, want: want };
        (*p).n = n + 1;
    }
    return 0;
}

/// A poller with its own wake channel, or null. Only the reactor thread may call `wait` and `free`; `set`
/// and `wake` may come from any thread.
@platform(windows)
pub unsafe fn sc_io_new() *mut void {
    startup();
    unsafe {
        let p = stdlib::calloc(1, sizeof(WinPoller)) as *mut WinPoller;
        if p == null {
            return null;
        }
        let regs = stdlib::calloc(WIN_INIT_CAP, sizeof(Reg)) as *mut Reg;
        let pfds = stdlib::calloc(WIN_INIT_CAP + 1, sizeof(pollfd)) as *mut pollfd;
        if regs == null || pfds == null {
            stdlib::free(regs);
            stdlib::free(pfds);
            stdlib::free(p);
            return null;
        }
        let (ok, r, w) = wake_pair();
        if !ok {
            stdlib::free(regs);
            stdlib::free(pfds);
            stdlib::free(p);
            return null;
        }
        (*p).regs = regs;
        (*p).cap = WIN_INIT_CAP;
        (*p).pfds = pfds;
        (*p).pfd_cap = WIN_INIT_CAP + 1;
        (*p).wake_r = r;
        (*p).wake_w = w;
        InitializeCriticalSection(&mut (*p).lock);
        return p;
    }
}

/// Destroy a poller from sc_io_new; null is ignored.
@platform(windows)
pub unsafe fn sc_io_free(ptr: *mut void) {
    let p = ptr as *mut WinPoller;
    if p == null {
        return;
    }
    unsafe {
        closesocket((*p).wake_r);
        closesocket((*p).wake_w);
        DeleteCriticalSection(&mut (*p).lock);
        stdlib::free((*p).regs);
        stdlib::free((*p).pfds);
        stdlib::free(p);
    }
}

/// Whether `fd` collides with the poller's own internal wake sockets.
@platform(windows)
pub unsafe fn sc_io_is_internal(ptr: *mut void, fd: i32) bool {
    let p = ptr as *const WinPoller;
    let s = sock_of(fd);
    return unsafe (s == (*p).wake_r || s == (*p).wake_w);
}

/// Interrupt a concurrent sc_io_wait; null is ignored. Callable from any thread.
@platform(windows)
pub unsafe fn sc_io_wake(ptr: *mut void) {
    let p = ptr as *mut WinPoller;
    if p == null {
        return;
    }
    if !unsafe atomic::cas_i32(&mut (*p).wake_pending, 0, 1, false, 4, 0) {
        return;
    }
    // A failed send is safe to drop: it fails only on a full buffer, which is unread wake bytes, so a wake
    // is already pending.
    let b: u8 = 1;
    let _ = unsafe send((*p).wake_w, &b, 1, 0);
}

/// Add the ONE-SHOT `want` bits to the interest in `fd`. 0 on success, -1 on failure. Callable from any thread.
@platform(windows)
pub unsafe fn sc_io_set(ptr: *mut void, fd: i32, want: i32, _known: i32) i32 {
    let p = ptr as *mut WinPoller;
    let s = sock_of(fd);
    if !sock_alive(s) || s == unsafe (*p).wake_r || s == unsafe (*p).wake_w {
        return -1;
    }
    let bits = want & (RD | WR);
    if bits == 0 {
        return 0;
    }
    let mut rc = 0;
    unsafe {
        EnterCriticalSection(&mut (*p).lock);
        rc = reg_add(p, s, bits);
        LeaveCriticalSection(&mut (*p).lock);
        // A WSAPoll already blocked on the old snapshot would not see this socket: wake it to rebuild.
        if rc == 0 {
            sc_io_wake(ptr);
        }
    }
    return rc;
}

/// Drop any queued WSAPoll registrations for `fd` after close, so a new socket reusing the handle does
/// not inherit stale interest.
@platform(windows)
pub unsafe fn sc_io_forget(ptr: *mut void, fd: i32) {
    if ptr == null {
        return;
    }
    let p = ptr as *mut WinPoller;
    let s = sock_of(fd);
    unsafe {
        EnterCriticalSection(&mut (*p).lock);
        let mut i: usize = 0;
        while i < (*p).n {
            if (*((*p).regs + i)).s == s {
                (*p).n = (*p).n - 1;
                *((*p).regs + i) = *((*p).regs + (*p).n);
            } else {
                i = i + 1;
            }
        }
        LeaveCriticalSection(&mut (*p).lock);
    }
}

// Fallback if WSAPoll ever returns WSAENOTSOCK: find and drop any dead registrations.
@platform(windows)
unsafe fn reap_dead(p: *mut WinPoller, out: *mut i32, max: i32) i32 {
    let mut k: usize = 0;
    unsafe {
        EnterCriticalSection(&mut (*p).lock);
        let mut i: usize = 0;
        while i < (*p).n && k < max as usize {
            let g = *((*p).regs + i);
            if sock_alive(g.s) {
                i = i + 1;
                continue;
            }
            out[3 * k] = fd_of(g.s);
            out[3 * k + 1] = 0;
            out[3 * k + 2] = g.want;
            k = k + 1;
            (*p).n = (*p).n - 1;
            *((*p).regs + i) = *((*p).regs + (*p).n);
        }
        LeaveCriticalSection(&mut (*p).lock);
    }
    return k as i32;
}

/// Apply up to `EV_MAX` batched one-shot registrations and optionally block in `WSAPoll` up to `timeout_ms`
/// (-1 = forever), collecting up to `max` events into `out` (three `i32` each).
@platform(windows)
pub unsafe fn sc_io_wait_batch(
    ptr: *mut void,
    ch_fds: *const i32,
    ch_dirs: *const i32,
    nch: i32,
    out: *mut i32,
    max: i32,
    timeout_ms: i32,
) i32 {
    let p = ptr as *mut WinPoller;
    let lim = if max > EV_MAX {
        EV_MAX
    } else {
        max
    };
    if nch > 0 {
        let mut k: usize = 0;
        let limit = if nch > EV_MAX {
            EV_MAX as usize
        } else {
            nch as usize
        };
        unsafe {
            EnterCriticalSection(&mut (*p).lock);
            for i in 0..limit {
                let fd = ch_fds[i];
                let dir = ch_dirs[i] & (RD | WR);
                let s = sock_of(fd);
                if dir == 0 {
                    continue;
                }
                if !sock_alive(s) || s == (*p).wake_r || s == (*p).wake_w || reg_add(p, s, dir) != 0 {
                    if k < lim as usize {
                        out[3 * k] = fd;
                        out[3 * k + 1] = ERR;
                        out[3 * k + 2] = dir;
                        k = k + 1;
                    }
                }
            }
            LeaveCriticalSection(&mut (*p).lock);
        }
        if k > 0 || timeout_ms == 0 {
            return k as i32;
        }
    }
    return unsafe wsa_wait(p, out, lim, timeout_ms);
}

@platform(windows)
unsafe fn wsa_wait(p: *mut WinPoller, out: *mut i32, lim: i32, timeout_ms: i32) i32 {
    unsafe {
        EnterCriticalSection(&mut (*p).lock);
        let n = (*p).n;
        let nfds = n + 1;
        if nfds > (*p).pfd_cap {
            let mut new_cap = if (*p).pfd_cap == 0 {
                WIN_INIT_CAP + 1
            } else {
                (*p).pfd_cap
            };
            while new_cap < nfds {
                new_cap = new_cap * 2;
            }
            let grown = stdlib::realloc((*p).pfds, new_cap * sizeof(pollfd)) as *mut pollfd;
            if grown == null {
                LeaveCriticalSection(&mut (*p).lock);
                return -1;
            }
            (*p).pfds = grown;
            (*p).pfd_cap = new_cap;
        }
        let pfds = (*p).pfds;
        *pfds = pollfd { fd: (*p).wake_r, events: POLLRDNORM, revents: 0 };
        for i in 0..n {
            let g = *((*p).regs + i);
            let mut ev: i16 = 0;
            if (g.want & RD) != 0 {
                ev = ev | POLLRDNORM;
            }
            if (g.want & WR) != 0 {
                ev = ev | POLLWRNORM;
            }
            *(pfds + i + 1) = pollfd { fd: g.s, events: ev, revents: 0 };
        }
        LeaveCriticalSection(&mut (*p).lock);

        let r = WSAPoll(pfds, nfds as u32, timeout_ms);
        if r == SOCKET_ERROR {
            return if WSAGetLastError() == WSAENOTSOCK {
                reap_dead(p, out, lim)
            } else {
                0
            };
        }
        if r == 0 {
            return 0;
        }
        let mut rem = r;
        if ((*pfds).revents & (POLLRDNORM | POLLERR | POLLHUP)) != 0 {
            let mut buf: [u8; 64] = [0u8; 64];
            while recv((*p).wake_r, &mut buf[0], 64, 0) > 0 {}
            atomic::store_i32(&mut (*p).wake_pending, 0, 4);
            rem = rem - 1;
        }
        if rem <= 0 {
            return 0;
        }
        let mut k: usize = 0;
        EnterCriticalSection(&mut (*p).lock);
        for j in 1..nfds {
            if rem <= 0 || k >= lim as usize {
                break;
            }
            let pe = *(pfds + j);
            let rev = pe.revents;
            if rev == 0 {
                continue;
            }
            rem = rem - 1;
            let s = pe.fd;
            // Fast path: index `j - 1` still holds `s` when `regs` was not mutated during WSAPoll.
            let mut idx: usize = (*p).n;
            if j - 1 < (*p).n && (*((*p).regs + (j - 1))).s == s {
                idx = j - 1;
            } else {
                for m in 0..(*p).n {
                    if (*((*p).regs + m)).s == s {
                        idx = m;
                        break;
                    }
                }
            }
            if idx >= (*p).n {
                continue;
            }
            let g = *((*p).regs + idx);
            let mut ready: i32 = 0;
            let mut dropped: i32 = 0;
            if (rev & POLLNVAL) != 0 {
                ready = 0;
                dropped = g.want;
                (*p).n = (*p).n - 1;
                *((*p).regs + idx) = *((*p).regs + (*p).n);
            } else if (rev & (POLLERR | POLLHUP)) != 0 {
                ready = if sock_alive(s) {
                    RD | WR
                } else {
                    0
                };
                dropped = g.want;
                (*p).n = (*p).n - 1;
                *((*p).regs + idx) = *((*p).regs + (*p).n);
            } else {
                let mut fired = 0;
                if (rev & (POLLRDNORM | POLLRDBAND)) != 0 && (g.want & RD) != 0 {
                    fired = fired | RD;
                }
                if (rev & POLLWRNORM) != 0 && (g.want & WR) != 0 {
                    fired = fired | WR;
                }
                if fired == 0 {
                    continue;
                }
                ready = fired;
                dropped = fired;
                let left = g.want & ~fired;
                if left == 0 {
                    (*p).n = (*p).n - 1;
                    *((*p).regs + idx) = *((*p).regs + (*p).n);
                } else {
                    (*((*p).regs + idx)).want = left;
                }
            }
            out[3 * k] = fd_of(s);
            out[3 * k + 1] = ready;
            out[3 * k + 2] = dropped;
            k = k + 1;
        }
        LeaveCriticalSection(&mut (*p).lock);
        return k as i32;
    }
}

/// Block up to `timeout_ms` (-1 = forever) and collect up to `max` events into `out`, three `i32` each:
/// the socket, its ready bits, and the interest bits the backend dropped by reporting it. The count, 0 on
/// timeout. Wake events never appear in `out`.
@platform(windows)
pub unsafe fn sc_io_wait(ptr: *mut void, out: *mut i32, max: i32, timeout_ms: i32) i32 {
    return unsafe sc_io_wait_batch(ptr, null, null, 0, out, max, timeout_ms);
}

/// One socket, no poller object: what a plain thread waits on. >0 ready, 0 timed out, -1 error;
/// `timeout_ms` < 0 waits forever.
@platform(windows)
pub unsafe fn sc_io_wait_fd(fd: i32, write: i32, timeout_ms: i32) i32 {
    startup();
    let mut p = pollfd {
        fd: sock_of(fd),
        events: if write != 0 {
            POLLWRNORM
        } else {
            POLLRDNORM
        },
        revents: 0,
    };
    let r = unsafe WSAPoll(&mut p, 1, timeout_ms);
    if r == SOCKET_ERROR {
        return -1;
    }
    if r > 0 && (p.revents & POLLNVAL) != 0 {
        unsafe WSASetLastError(WSAENOTSOCK);
        return -1;
    }
    return r;
}

// ---- sockets ---------------------------------------------------------------------------------------------
//
// One implementation over both socket APIs: Winsock is Berkeley sockets with other spellings (closesocket,
// ioctlsocket, an int length, char* option values) plus two real semantic differences, both marked where
// they occur: SO_REUSEADDR means "steal the port" rather than "reuse a dead one", and a non-blocking
// connect reports WSAEWOULDBLOCK where POSIX says EINPROGRESS.

// A descriptor crosses into Super-C as an i32. On Windows a SOCKET is a handle-sized value, but Microsoft
// guarantees it fits in 32 bits for exactly this reason, and INVALID_SOCKET narrows to -1, so the "< 0 means
// failure" test the callers use keeps working.
@platform(windows)
fn fd_of(s: usize) i32 {
    return s as i32;
}

@platform(windows)
fn sock_of(fd: i32) usize {
    return (fd as isize) as usize;
}

@platform(macos | ios | linux | android)
const fn fd_of(s: i32) i32 {
    return s;
}

@platform(macos | ios | linux | android)
const fn sock_of(fd: i32) i32 {
    return fd;
}

@platform(windows)
fn close_sock(s: usize) {
    let _ = unsafe closesocket(s);
}

@platform(macos | ios | linux | android)
fn close_sock(s: i32) {
    let _ = unsafe unistd::close(s);
}

// Network byte order is big-endian.
@platform(!wasm)
const fn ntohs(x: u16) u16 {
    if ENDIAN == Endian::Little {
        return (x & 0xFF) << 8 | x >> 8;
    }
    return x;
}

@platform(windows)
fn htonl(x: u32) u32 {
    if ENDIAN == Endian::Little {
        return (x & 0xFF) << 24 | (x & 0xFF00) << 8 | x >> 8 & 0xFF00 | x >> 24;
    }
    return x;
}

// Winsock needs a process-wide startup before any socket call; POSIX needs nothing. Idempotent and safe from
// several threads, because a listener can be bound before the reactor ever starts. 0 not started, 1
// starting, 2 started.
@platform(windows)
static mut WS_STATE: i32 = 0;

@platform(windows)
fn startup() {
    let st = (&mut unsafe WS_STATE) as *mut i32;
    if unsafe atomic::cas_i32(st, 0, 1, false, 4, 4) {
        let mut d = unsafe zeroed::<WSADATA>();
        let _ = unsafe WSAStartup(0x0202, &mut d);
        unsafe atomic::store_i32(st, 2, 4);
        return;
    }
    while unsafe atomic::load_i32(st, 4) != 2 {
        unsafe Sleep(0);
    }
}

@platform(macos | ios | linux | android)
const fn startup() {}

@platform(windows)
unsafe fn open_socket(family: i32, kind: i32, proto: i32) usize {
    // WSA_FLAG_OVERLAPPED is what socket() sets; NO_HANDLE_INHERIT keeps the handle out of children.
    return unsafe WSASocketW(family, kind, proto, null, 0, WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT);
}

@platform(linux | android)
unsafe fn open_socket(family: i32, kind: i32, proto: i32) i32 {
    return unsafe socket(family, kind | SOCK_CLOEXEC, proto);
}

@platform(macos | ios)
unsafe fn open_socket(family: i32, kind: i32, proto: i32) i32 {
    let s = unsafe socket(family, kind, proto);
    cloexec(s);
    return s;
}

@platform(windows)
unsafe fn accept_socket(l: usize) usize {
    let s = unsafe accept(l, null, null);
    if s != INVALID_SOCKET {
        let _ = unsafe SetHandleInformation(ptr::from_addr_mut::<void>(s), HANDLE_FLAG_INHERIT, 0);
    }
    return s;
}

@platform(linux | android)
unsafe fn accept_socket(l: i32) i32 {
    return unsafe accept4(l, null, null, SOCK_CLOEXEC);
}

@platform(macos | ios)
unsafe fn accept_socket(l: i32) i32 {
    let s = unsafe accept(l, null, null);
    cloexec(s);
    return s;
}

// getaddrinfo reports through its result, not errno: a name that does not resolve fails as "host
// unreachable", which the callers classify as Unreachable. EAI_SYSTEM already left its errno. The list, or
// null.
@platform(windows)
unsafe fn resolve(host: *const char, svc: *const char, hints: &addrinfo) *mut addrinfo {
    let mut out: *mut addrinfo = null;
    if unsafe getaddrinfo(host, svc, hints, &mut out) == 0 {
        return out;
    }
    set_err(WSAEHOSTUNREACH);
    return null;
}

@platform(macos | ios | linux | android)
unsafe fn resolve(host: *const char, svc: *const char, hints: &addrinfo) *mut addrinfo {
    let mut out: *mut addrinfo = null;
    let r = unsafe getaddrinfo(host, svc, hints, &mut out);
    if r == 0 {
        return out;
    }
    if r != EAI_SYSTEM {
        set_err(EHOSTUNREACH);
    }
    return null;
}

// `port` as decimal text with its NUL, as snprintf's "%d" writes it: the service name for getaddrinfo,
// built with no allocation between a failing call and the caller reading its error.
@platform(!wasm)
const fn port_text(port: i32) [char; 12] {
    let mut digits: [u8; 10] = [0u8; 10];
    let mut n: usize = 0;
    let mut v: u32 = if port < 0 {
        (0 - port as i64) as u32
    } else {
        port as u32
    };
    loop {
        unsafe digits[n] = b'0' + (v % 10) as u8;
        n = n + 1;
        v = v / 10;
        if v == 0 {
            break;
        }
    }
    let mut out: [char; 12] = [0 as char; 12];
    let mut at: usize = 0;
    if port < 0 {
        out[0] = b'-' as char;
        at = 1;
    }
    while n > 0 {
        n = n - 1;
        unsafe {
            out[at] = digits[n] as char;
        }
        at = at + 1;
    }
    return out;
}

// Resolve host:port for a local socket of `kind` and hand back the list. `host` null or empty means "any".
@platform(!wasm)
unsafe fn resolve_local(host: *const char, port: i32, kind: i32) *mut addrinfo {
    let any = host == null || (unsafe host[0]) as u8 == 0;
    let svc = port_text(port);
    let hints = addrinfo {
        ai_flags: if any {
            AI_PASSIVE
        } else {
            0
        },
        ai_family: AF_UNSPEC, // IPv4 or IPv6, whichever the name resolves to
        ai_socktype: kind,
    };
    let node: *const char = if any {
        null
    } else {
        host
    };
    return unsafe resolve(node, &svc[0], &hints);
}

// "Let me have this port if nobody is really using it." The two systems spell that differently, and the
// POSIX spelling on Windows would be wrong: there SO_REUSEADDR means "bind even though someone is LISTENING
// here", so two listeners could share a port and this layer would never report AddressInUse. Windows already
// allows binding a TIME_WAIT port again, and SO_EXCLUSIVEADDRUSE is what a server wants instead: it keeps
// anyone else from taking the port.
@platform(windows)
fn reuse_addr(s: usize) {
    let one: i32 = 1;
    let _ = unsafe setsockopt(s, SOL_SOCKET, SO_EXCLUSIVEADDRUSE, &one, 4);
}

@platform(macos | ios | linux | android)
fn reuse_addr(s: i32) {
    let one: i32 = 1;
    let _ = unsafe setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, 4);
}

@platform(!wasm)
fn no_delay(s: Sock) {
    let one: i32 = 1;
    let _ = unsafe setsockopt(s, IPPROTO_TCP, TCP_NODELAY, &one, 4);
}

// ---- Unix-domain stream sockets (POSIX) ----------------------------------------------------------------

@platform(macos | ios)
extern "C" "sys/un.h" {
    struct sockaddr_un {
        pub sun_len: u8,
        pub sun_family: u8,
        pub sun_path: [char; 104],
    }
}

@platform(linux | android)
extern "C" "sys/un.h" {
    struct sockaddr_un {
        pub sun_family: u16,
        pub sun_path: [char; 108],
    }
}

// unistd.h declares getpeereid only outside strict POSIX mode, which the build uses: a block without a
// header gives it a prototype from this declaration.
@platform(macos | ios)
extern "C" {
    fn getpeereid(fd: i32, uid: *mut u32, gid: *mut u32) i32;
}

@platform(macos | ios | linux | android)
extern "C" "unistd.h" {
    fn getuid() u32;
}

// Linux `struct ucred` (sys/socket.h declares it only under _GNU_SOURCE): what SO_PEERCRED reads.
@platform(linux | android)
struct PeerCred {
    pub pid: i32,
    pub uid: u32,
    pub gid: u32,
}

@platform(linux | android)
const SO_PEERCRED: i32 = 17;

const AF_UNIX: i32 = 1;

@platform(macos | ios)
type SaFamily = u8;
@platform(linux | android)
type SaFamily = u16;

// The address of socket path `path[0..n]` into `a`: false when the path does not fit or holds a NUL.
@platform(macos | ios | linux | android)
fn unix_addr(path: *const u8, n: usize, a: &mut sockaddr_un) bool {
    if n == 0 || n >= sizeof(sockaddr_un) - 2 {
        return false;
    }
    let dst = ((&mut a.sun_path[0]) as *mut char) as *mut u8;
    for i in 0..n {
        let b = unsafe path[i];
        if b == 0 {
            return false;
        }
        unsafe dst[i] = b;
    }
    a.sun_family = AF_UNIX as SaFamily;
    return true;
}

/// A blocking Unix-domain stream socket bound to path `path[0..n]` and listening, or -1. The socket file
/// takes the process's file-creation mask: create it in an owner-only directory.
@platform(macos | ios | linux | android)
pub unsafe fn sc_unix_listen(path: *const u8, n: usize, backlog: i32) i32 {
    let mut a = unsafe zeroed::<sockaddr_un>();
    if !unix_addr(path, n, &mut a) {
        set_err(EINVAL);
        return -1;
    }
    unsafe {
        let s = open_socket(AF_UNIX, SOCK_STREAM, 0);
        if s < 0 {
            return -1;
        }
        if bind(s, ((&a) as *const sockaddr_un) as *const sockaddr, sizeof(sockaddr_un) as socklen_t) != 0 || listen(
            s,
            backlog,
        ) != 0 {
            return fail_close(s);
        }
        return s;
    }
}

/// Accept one connection on blocking Unix-domain socket `lfd`: the new blocking descriptor, or -1.
@platform(macos | ios | linux | android)
pub unsafe fn sc_unix_accept(lfd: i32) i32 {
    return unsafe accept_socket(lfd);
}

/// A blocking Unix-domain stream socket connected to path `path[0..n]`, or -1.
@platform(macos | ios | linux | android)
pub unsafe fn sc_unix_connect(path: *const u8, n: usize) i32 {
    let mut a = unsafe zeroed::<sockaddr_un>();
    if !unix_addr(path, n, &mut a) {
        set_err(EINVAL);
        return -1;
    }
    unsafe {
        let s = open_socket(AF_UNIX, SOCK_STREAM, 0);
        if s < 0 {
            return -1;
        }
        if connect(s, ((&a) as *const sockaddr_un) as *const sockaddr, sizeof(sockaddr_un) as socklen_t) != 0 {
            return fail_close(s);
        }
        return s;
    }
}

/// The user ID of the process at the other end of connected Unix-domain socket `fd` into `*uid`: 0, or -1.
@platform(macos | ios)
pub unsafe fn sc_peer_uid(fd: i32, uid: *mut u32) i32 {
    let mut gid: u32 = 0;
    return unsafe getpeereid(fd, uid, &mut gid);
}

/// The user ID of the process at the other end of connected Unix-domain socket `fd` into `*uid`: 0, or -1.
@platform(linux | android)
pub unsafe fn sc_peer_uid(fd: i32, uid: *mut u32) i32 {
    let mut c = PeerCred { pid: 0, uid: 0, gid: 0 };
    let mut n = sizeof(PeerCred) as socklen_t;
    if unsafe getsockopt(fd, SOL_SOCKET, SO_PEERCRED, (&mut c) as *mut PeerCred, &mut n) != 0 {
        return -1;
    }
    unsafe *uid = c.uid;
    return 0;
}

/// The real user ID of the process.
@platform(macos | ios | linux | android)
pub fn sc_uid() u32 {
    return unsafe getuid();
}

// Close `s` after a failure, keep the failure's error, and return -1.
@platform(!wasm)
fn fail_close(s: Sock) i32 {
    let e = last_err();
    close_sock(s);
    set_err(e);
    return -1;
}

// The address length of a resolved address, as the socket calls take it.
@platform(windows)
unsafe fn addr_len(ai: *const addrinfo) socklen_t {
    return (unsafe (*ai).ai_addrlen) as socklen_t;
}

@platform(macos | ios | linux | android)
unsafe const fn addr_len(ai: *const addrinfo) socklen_t {
    return unsafe (*ai).ai_addrlen;
}

// A buffer length as recv, send, sendto and recvfrom take it: an int on Windows.
@platform(windows)
fn buf_len(n: usize) BufLen {
    return n as BufLen;
}

@platform(macos | ios | linux | android)
const fn buf_len(n: usize) BufLen {
    return n;
}

// A transfer's result as the callers take it: Winsock returns an int.
@platform(windows)
fn ssize(r: i32) isize {
    return r as isize;
}

@platform(macos | ios | linux | android)
const fn ssize(r: isize) isize {
    return r;
}

// "Not finished yet" for a non-blocking connect: the same state on both systems, and the caller waits for
// writability either way before it asks sc_tcp_connect_result what happened.
@platform(windows)
const CONNECT_PENDING: i32 = WSAEWOULDBLOCK;
@platform(macos | ios | linux | android)
const CONNECT_PENDING: i32 = EINPROGRESS;

/// A non-blocking listening TCP socket on `host:port` (port 0 = let the OS choose); the descriptor, or -1.
@platform(!wasm)
pub unsafe fn sc_tcp_listen(host: *const char, port: i32, backlog: i32) i32 {
    startup();
    let ai = unsafe resolve_local(host, port, SOCK_STREAM);
    if ai == null {
        return -1;
    }
    unsafe {
        let s = open_socket((*ai).ai_family, (*ai).ai_socktype, (*ai).ai_protocol);
        if fd_of(s) < 0 {
            let e = last_err();
            freeaddrinfo(ai);
            set_err(e);
            return -1;
        }
        reuse_addr(s);
        if bind(s, (*ai).ai_addr, addr_len(ai)) != 0 || listen(s, backlog) != 0 {
            let e = last_err(); // before the cleanup below can reset it: this is AddressInUse
            freeaddrinfo(ai);
            close_sock(s);
            set_err(e);
            return -1;
        }
        freeaddrinfo(ai);
        if sc_io_set_nonblocking(fd_of(s)) != 0 {
            return fail_close(s);
        }
        return fd_of(s);
    }
}

/// The local port a socket is bound to, or -1: how a caller learns the port after binding to 0.
@platform(!wasm)
pub unsafe fn sc_tcp_port(fd: i32) i32 {
    let mut ss = unsafe zeroed::<sockaddr_storage>();
    let sa = ((&mut ss) as *mut sockaddr_storage) as *mut sockaddr;
    let mut len = sizeof(sockaddr_storage) as socklen_t;
    if unsafe getsockname(sock_of(fd), sa, &mut len) != 0 {
        return -1;
    }
    let family = (unsafe (*sa).sa_family) as i32;
    if family == AF_INET {
        return ntohs(unsafe (*(sa as *const sockaddr_in)).sin_port);
    }
    if family == AF_INET6 {
        return ntohs(unsafe (*(sa as *const sockaddr_in6)).sin6_port);
    }
    return -1;
}

/// Accept one connection on a listening socket; the new non-blocking descriptor, or -1 (with
/// sc_io_would_block() meaning "not yet").
@platform(!wasm)
pub unsafe fn sc_tcp_accept(lfd: i32) i32 {
    let s = unsafe accept_socket(sock_of(lfd));
    if fd_of(s) < 0 {
        return -1; // nothing ran since the failure, so the error is still the caller's
    }
    if unsafe sc_io_set_nonblocking(fd_of(s)) != 0 {
        return fail_close(s);
    }
    no_delay(s);
    return fd_of(s);
}

/// Start a non-blocking connect to `host:port`; the descriptor, or -1 on immediate failure. The socket is
/// writable once the connect resolves; sc_tcp_connect_result then reports it.
@platform(!wasm)
pub unsafe fn sc_tcp_connect(host: *const char, port: i32) i32 {
    startup();
    let ai = unsafe resolve_local(host, port, SOCK_STREAM);
    if ai == null {
        return -1;
    }
    unsafe {
        let s = open_socket((*ai).ai_family, (*ai).ai_socktype, (*ai).ai_protocol);
        if fd_of(s) < 0 {
            let e = last_err();
            freeaddrinfo(ai);
            set_err(e);
            return -1;
        }
        if sc_io_set_nonblocking(fd_of(s)) != 0 {
            let e = last_err();
            freeaddrinfo(ai);
            close_sock(s);
            set_err(e);
            return -1;
        }
        let r = connect(s, (*ai).ai_addr, addr_len(ai));
        let cerr = last_err(); // freeaddrinfo below would reset it
        freeaddrinfo(ai);
        set_err(cerr);
        if r == 0 || cerr == CONNECT_PENDING {
            no_delay(s);
            return fd_of(s);
        }
        close_sock(s);
        set_err(cerr);
        return -1;
    }
}

/// 0 once a pending connect succeeded, else the failure's error code; -1 when the socket cannot be asked.
@platform(!wasm)
pub unsafe fn sc_tcp_connect_result(fd: i32) i32 {
    let mut err: i32 = 0;
    let mut len = sizeof(i32) as socklen_t;
    if unsafe getsockopt(sock_of(fd), SOL_SOCKET, SO_ERROR, &mut err, &mut len) != 0 {
        return -1;
    }
    return err;
}

/// A non-blocking UDP socket bound to `host:port` (port 0 = let the OS choose; ask sc_tcp_port); the
/// descriptor, or -1.
@platform(!wasm)
pub unsafe fn sc_udp_bind(host: *const char, port: i32) i32 {
    startup();
    let ai = unsafe resolve_local(host, port, SOCK_DGRAM);
    if ai == null {
        return -1;
    }
    unsafe {
        let s = open_socket((*ai).ai_family, (*ai).ai_socktype, (*ai).ai_protocol);
        if fd_of(s) < 0 {
            let e = last_err();
            freeaddrinfo(ai);
            set_err(e);
            return -1;
        }
        reuse_addr(s);
        if bind(s, (*ai).ai_addr, addr_len(ai)) != 0 {
            let e = last_err();
            freeaddrinfo(ai);
            close_sock(s);
            set_err(e);
            return -1;
        }
        freeaddrinfo(ai);
        if sc_io_set_nonblocking(fd_of(s)) != 0 {
            return fail_close(s);
        }
        return fd_of(s);
    }
}

/// Send one datagram to `host:port`, non-blocking; bytes sent, or -1. The address is resolved per call,
/// which keeps the callers free of any sockaddr; a sender in a tight loop should hold a connected socket
/// instead.
@platform(!wasm)
pub unsafe fn sc_udp_send_to(fd: i32, buf: *const void, n: usize, host: *const char, port: i32) isize {
    let svc = port_text(port);
    let hints = addrinfo { ai_family: AF_UNSPEC, ai_socktype: SOCK_DGRAM };
    let ai = unsafe resolve(host, &svc[0], &hints);
    if ai == null {
        return -1;
    }
    unsafe {
        let r = ssize(sendto(sock_of(fd), buf, buf_len(n), 0, (*ai).ai_addr, addr_len(ai)));
        let e = last_err(); // freeaddrinfo below would reset it
        freeaddrinfo(ai);
        set_err(e);
        return r;
    }
}

/// Receive one datagram, non-blocking; bytes received, or -1 (with sc_io_would_block() meaning "nothing
/// waiting"). The sender's address is discarded.
@platform(!wasm)
pub unsafe fn sc_udp_recv(fd: i32, buf: *mut void, n: usize) isize {
    return ssize(unsafe recvfrom(sock_of(fd), buf, buf_len(n), 0, null, null));
}
