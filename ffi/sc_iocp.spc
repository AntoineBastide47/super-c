// Windows I/O Completion Port (IOCP) completion substrate: native overlapped socket and file I/O
// with zero `FD_SETSIZE` ceiling and batched `GetQueuedCompletionStatusEx` reaping. Import with
// `@platform(windows) import sc_iocp;`.
//
// Sockets created by `ffi/sc_io.spc` already carry `WSA_FLAG_OVERLAPPED`. Files opened here carry
// `FILE_FLAG_OVERLAPPED`. Without `FILE_SKIP_COMPLETION_PORT_ON_SUCCESS`, every accepted overlapped
// call (both immediate success and `ERROR_IO_PENDING`/`WSA_IO_PENDING`) posts a completion packet to
// the IOCP, giving one uniform completion path.

@platform(windows)
import std::mem::ptr;

@platform(windows)
pub const WAKE_KEY: usize = 0xFFFFFFFFFFFFFFFFusize;
@platform(windows)
pub const IOCP_MAX_BATCH: u32 = 256;

@platform(windows)
pub const ERROR_IO_PENDING: i32 = 997;
@platform(windows)
pub const ERROR_HANDLE_EOF: i32 = 38;
@platform(windows)
pub const ERROR_OPERATION_ABORTED: i32 = 995;
@platform(windows)
pub const ERROR_INVALID_PARAMETER: i32 = 87;
@platform(windows)
pub const WSA_IO_PENDING: i32 = 997;
@platform(windows)
pub const STATUS_END_OF_FILE: u32 = 0xC0000011u32;
@platform(windows)
pub const STATUS_CANCELLED: u32 = 0xC0000120u32;

@platform(windows)
const GENERIC_READ: u32 = 0x80000000u32;
@platform(windows)
const GENERIC_WRITE: u32 = 0x40000000u32;
@platform(windows)
const FILE_SHARE_ALL: u32 = 1u32 | 2u32 | 4u32;
@platform(windows)
const CREATE_ALWAYS: u32 = 2u32;
@platform(windows)
const OPEN_EXISTING: u32 = 3u32;
@platform(windows)
const OPEN_ALWAYS: u32 = 4u32;
@platform(windows)
const TRUNCATE_EXISTING: u32 = 5u32;
@platform(windows)
const FILE_FLAG_OVERLAPPED: u32 = 0x40000000u32;
@platform(windows)
const FILE_ATTRIBUTE_NORMAL: u32 = 0x80u32;
@platform(windows)
const INFINITE_MS: u32 = 0xFFFFFFFFu32;
@platform(windows)
const WAIT_TIMEOUT: i32 = 258;

@platform(windows)
@no_const
@ordered
pub struct Overlapped {
    pub internal: usize,
    pub internal_high: usize,
    pub offset: u32,
    pub offset_high: u32,
    pub h_event: *mut void,
}

@platform(windows)
@no_const
@ordered
pub struct OverlappedEntry {
    pub completion_key: usize,
    pub overlapped: *mut Overlapped,
    pub internal: usize,
    pub bytes_transferred: u32,
    pub pad: u32,
}

@platform(windows)
@no_const
@ordered
pub struct WsaBuf {
    pub len: u32,
    pub pad: u32,
    pub buf: *mut u8,
}

@platform(windows)
static_assert(sizeof(Overlapped) == 32, "OVERLAPPED ABI mismatch");
@platform(windows)
static_assert(sizeof(OverlappedEntry) == 32, "OVERLAPPED_ENTRY ABI mismatch");
@platform(windows)
static_assert(sizeof(WsaBuf) == 16, "WSABUF ABI mismatch");

@platform(windows)
@link("ws2_32")
extern "C" "ws2tcpip.h" {
    fn WSAGetLastError() i32;
    fn WSARecv(
        s: usize,
        bufs: *mut void,
        buf_count: u32,
        bytes_recvd: *mut void,
        flags: *mut void,
        overlapped: *mut void,
        routine: *mut void,
    ) i32;
    fn WSASend(
        s: usize,
        bufs: *mut void,
        buf_count: u32,
        bytes_sent: *mut void,
        flags: u32,
        overlapped: *mut void,
        routine: *mut void,
    ) i32;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetLastError() u32;
    fn CreateIoCompletionPort(file_handle: *mut void, existing_port: *mut void, completion_key: usize, num_threads: u32) *mut void;
    fn GetQueuedCompletionStatusEx(
        port: *mut void,
        entries: *mut void,
        count: u32,
        removed: *mut void,
        timeout_ms: u32,
        alertable: i32,
    ) i32;
    fn PostQueuedCompletionStatus(port: *mut void, bytes: u32, completion_key: usize, overlapped: *mut void) i32;
    fn CancelIoEx(handle: *mut void, overlapped: *mut void) i32;
    fn CloseHandle(handle: *mut void) i32;
    fn CreateFileW(
        path: *const u16,
        access: u32,
        share: u32,
        security: *mut void,
        disposition: u32,
        flags_and_attrs: u32,
        template: *mut void,
    ) *mut void;
    fn ReadFile(handle: *mut void, buf: *mut void, bytes_to_read: u32, bytes_read: *mut void, overlapped: *mut void) i32;
    fn WriteFile(
        handle: *mut void,
        buf: *const void,
        bytes_to_write: u32,
        bytes_written: *mut void,
        overlapped: *mut void,
    ) i32;
    fn FlushFileBuffers(handle: *mut void) i32;
    fn GetFileSizeEx(handle: *mut void, size: *mut void) i32;
    fn GetOverlappedResult(handle: *mut void, overlapped: *mut void, bytes: *mut void, wait: i32) i32;
    fn CreateEventW(sec: *mut void, manual_reset: i32, init_state: i32, name: *const u16) *mut void;
}

@platform(windows)
pub fn invalid_handle() *mut void {
    return ptr::from_addr_mut::<void>((-1isize) as usize);
}

@platform(windows)
pub unsafe fn sc_iocp_new() *mut void {
    return unsafe CreateIoCompletionPort(invalid_handle(), null, 0, 1);
}

@platform(windows)
pub unsafe fn sc_iocp_free(iocp: *mut void) {
    if iocp != null {
        let _ = unsafe CloseHandle(iocp);
    }
}

/// Associate an OS handle (file or socket) with `iocp`. Returns true on success (or if already bound).
@platform(windows)
pub unsafe fn sc_iocp_attach_handle(iocp: *mut void, h: *mut void, key: usize) bool {
    let r = unsafe CreateIoCompletionPort(h, iocp, key, 0);
    if r != null {
        return true;
    }
    return (unsafe GetLastError()) as i32 == ERROR_INVALID_PARAMETER;
}

@platform(windows)
pub unsafe fn sc_iocp_attach_socket(iocp: *mut void, fd: i32, key: usize) bool {
    if fd < 0 {
        return false;
    }
    let h = ptr::from_addr_mut::<void>((fd as u32) as usize);
    return unsafe sc_iocp_attach_handle(iocp, h, key);
}

@platform(windows)
pub unsafe fn sc_iocp_wake(iocp: *mut void) {
    if iocp != null {
        let _ = unsafe PostQueuedCompletionStatus(iocp, 0, WAKE_KEY, null);
    }
}

/// Dequeue up to `max` completion entries. `timeout_ms < 0` waits indefinitely.
/// Returns the number of entries dequeued (0 on timeout), or -1 on fatal error.
@platform(windows)
pub unsafe fn sc_iocp_wait(iocp: *mut void, entries: *mut OverlappedEntry, max: u32, timeout_ms: i32) i32 {
    let mut removed: u32 = 0;
    let ms: u32 = if timeout_ms < 0 {
        INFINITE_MS
    } else {
        timeout_ms as u32
    };
    let ok = unsafe GetQueuedCompletionStatusEx(iocp, entries, max, (&mut removed) as *mut u32, ms, 0);
    if ok != 0 {
        return removed as i32;
    }
    if (unsafe GetLastError()) as i32 == WAIT_TIMEOUT {
        return 0;
    }
    return -1;
}

@platform(windows)
pub unsafe fn sc_iocp_cancel(h: *mut void, ov: *mut Overlapped) bool {
    return unsafe CancelIoEx(h, ov) != 0;
}

@platform(windows)
pub unsafe fn sc_iocp_cancel_socket(fd: i32, ov: *mut Overlapped) bool {
    if fd < 0 {
        return false;
    }
    let h = ptr::from_addr_mut::<void>((fd as u32) as usize);
    return unsafe CancelIoEx(h, ov) != 0;
}

/// Start an overlapped `WSARecv` on `fd`. Returns 0 if a completion packet will arrive on the IOCP,
/// or a negative Winsock error code if no completion packet was queued.
@platform(windows)
pub unsafe fn sc_iocp_wsa_recv(fd: i32, wbuf: *mut WsaBuf, flags_out: *mut u32, ov: *mut Overlapped) i32 {
    unsafe {
        *ov = Reflect::zeroed::<Overlapped>();
        *flags_out = 0;
    }
    let rc = unsafe WSARecv((fd as u32) as usize, wbuf, 1, null, flags_out, ov, null);
    if rc == 0 {
        return 0;
    }
    let e = unsafe WSAGetLastError();
    if e == WSA_IO_PENDING {
        return 0;
    }
    return if e > 0 {
        -e
    } else {
        -1
    };
}

/// Start an overlapped `WSASend` on `fd`. Returns 0 if a completion packet will arrive on the IOCP,
/// or a negative Winsock error code if no completion packet was queued.
@platform(windows)
pub unsafe fn sc_iocp_wsa_send(fd: i32, wbuf: *mut WsaBuf, ov: *mut Overlapped) i32 {
    unsafe {
        *ov = Reflect::zeroed::<Overlapped>();
    }
    let rc = unsafe WSASend((fd as u32) as usize, wbuf, 1, null, 0, ov, null);
    if rc == 0 {
        return 0;
    }
    let e = unsafe WSAGetLastError();
    if e == WSA_IO_PENDING {
        return 0;
    }
    return if e > 0 {
        -e
    } else {
        -1
    };
}

/// Open a file with `FILE_FLAG_OVERLAPPED` for IOCP async I/O. Returns `invalid_handle()` on error.
@platform(windows)
pub unsafe fn sc_iocp_open_file(path_utf16: *const u16, read: bool, write: bool, create: bool, truncate: bool) *mut void {
    let mut access: u32 = 0;
    if read {
        access = access | GENERIC_READ;
    }
    if write {
        access = access | GENERIC_WRITE;
    }
    let disp: u32 = if create && truncate {
        CREATE_ALWAYS
    } else if create {
        OPEN_ALWAYS
    } else if truncate {
        TRUNCATE_EXISTING
    } else {
        OPEN_EXISTING
    };
    return unsafe CreateFileW(
        path_utf16,
        access,
        FILE_SHARE_ALL,
        null,
        disp,
        FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OVERLAPPED,
        null,
    );
}

@platform(windows)
pub unsafe fn sc_iocp_close_file(h: *mut void) i32 {
    if h == null || h == invalid_handle() {
        return 0;
    }
    return if unsafe CloseHandle(h) != 0 {
        0
    } else {
        -1
    };
}

@platform(windows)
pub unsafe fn sc_iocp_file_size(h: *mut void) i64 {
    let mut sz: i64 = 0;
    if unsafe GetFileSizeEx(h, (&mut sz) as *mut i64) == 0 {
        return -1;
    }
    return sz;
}

@platform(windows)
pub unsafe fn sc_iocp_file_flush(h: *mut void) i32 {
    return if unsafe FlushFileBuffers(h) != 0 {
        0
    } else {
        -((unsafe GetLastError()) as i32)
    };
}

/// Start an overlapped `ReadFile` at `offset`. Returns 0 if a completion packet will arrive on the IOCP,
/// 1 if immediate EOF (no packet queued), or negative Win32 error code (no packet queued).
@platform(windows)
pub unsafe fn sc_iocp_read_file(h: *mut void, buf: *mut u8, len: u32, offset: u64, ov: *mut Overlapped) i32 {
    unsafe {
        *ov = Reflect::zeroed::<Overlapped>();
        (*ov).offset = (offset & 0xFFFFFFFFu64) as u32;
        (*ov).offset_high = (offset >> 32) as u32;
    }
    let ok = unsafe ReadFile(h, buf, len, null, ov);
    if ok != 0 {
        return 0;
    }
    let e = (unsafe GetLastError()) as i32;
    if e == ERROR_IO_PENDING {
        return 0;
    }
    if e == ERROR_HANDLE_EOF {
        return 1;
    }
    return if e > 0 {
        -e
    } else {
        -1
    };
}

/// Start an overlapped `WriteFile` at `offset`. Returns 0 if a completion packet will arrive on the IOCP,
/// or negative Win32 error code (no packet queued).
@platform(windows)
pub unsafe fn sc_iocp_write_file(h: *mut void, buf: *const u8, len: u32, offset: u64, ov: *mut Overlapped) i32 {
    unsafe {
        *ov = Reflect::zeroed::<Overlapped>();
        (*ov).offset = (offset & 0xFFFFFFFFu64) as u32;
        (*ov).offset_high = (offset >> 32) as u32;
    }
    let ok = unsafe WriteFile(h, buf, len, null, ov);
    if ok != 0 {
        return 0;
    }
    let e = (unsafe GetLastError()) as i32;
    if e == ERROR_IO_PENDING {
        return 0;
    }
    return if e > 0 {
        -e
    } else {
        -1
    };
}

/// Decode the result of a completed `OverlappedEntry`: non-negative bytes transferred on success
/// (0 on EOF), or negative error code on failure.
@platform(windows)
pub unsafe fn sc_iocp_decode_entry(h: *mut void, entry: *const OverlappedEntry) isize {
    let status = (unsafe (*entry).internal) as u32;
    if status == 0 {
        return (unsafe (*entry).bytes_transferred) as isize;
    }
    if status == STATUS_END_OF_FILE {
        return 0;
    }
    if status == STATUS_CANCELLED {
        return (-ERROR_OPERATION_ABORTED) as isize;
    }
    let mut bytes: u32 = 0;
    if unsafe GetOverlappedResult(h, (*entry).overlapped, (&mut bytes) as *mut u32, 0) != 0 {
        return bytes as isize;
    }
    let e = (unsafe GetLastError()) as i32;
    if e == ERROR_HANDLE_EOF {
        return 0;
    }
    return if e > 0 {
        -(e as isize)
    } else {
        -1
    };
}

/// Synchronous overlapped `ReadFile` safe on handles already bound to an IOCP: sets bit 0 of
/// `OVERLAPPED.hEvent` so Windows suppresses IOCP completion notification for this operation.
@platform(windows)
pub unsafe fn sc_iocp_read_file_sync(h: *mut void, buf: *mut u8, len: u32, offset: u64) isize {
    let ev = unsafe CreateEventW(null, 1, 0, null);
    if ev == null {
        return -((unsafe GetLastError()) as isize);
    }
    let mut ov = unsafe Reflect::zeroed::<Overlapped>();
    ov.offset = (offset & 0xFFFFFFFFu64) as u32;
    ov.offset_high = (offset >> 32) as u32;
    ov.h_event = ptr::from_addr_mut::<void>(ev as usize | 1usize);
    let ok = unsafe ReadFile(h, buf, len, null, (&mut ov) as *mut Overlapped);
    if ok == 0 {
        let e = (unsafe GetLastError()) as i32;
        if e == ERROR_HANDLE_EOF {
            let _ = unsafe CloseHandle(ev);
            return 0;
        }
        if e != ERROR_IO_PENDING {
            let _ = unsafe CloseHandle(ev);
            return if e > 0 {
                -(e as isize)
            } else {
                -1
            };
        }
    }
    let mut bytes: u32 = 0;
    let res = unsafe GetOverlappedResult(h, (&mut ov) as *mut Overlapped, (&mut bytes) as *mut u32, 1);
    let err = if res == 0 {
        (unsafe GetLastError()) as i32
    } else {
        0
    };
    let _ = unsafe CloseHandle(ev);
    if res != 0 {
        return bytes as isize;
    }
    if err == ERROR_HANDLE_EOF {
        return 0;
    }
    return if err > 0 {
        -(err as isize)
    } else {
        -1
    };
}

/// Synchronous overlapped `WriteFile` safe on handles already bound to an IOCP: sets bit 0 of
/// `OVERLAPPED.hEvent` so Windows suppresses IOCP completion notification for this operation.
@platform(windows)
pub unsafe fn sc_iocp_write_file_sync(h: *mut void, buf: *const u8, len: u32, offset: u64) isize {
    let ev = unsafe CreateEventW(null, 1, 0, null);
    if ev == null {
        return -((unsafe GetLastError()) as isize);
    }
    let mut ov = unsafe Reflect::zeroed::<Overlapped>();
    ov.offset = (offset & 0xFFFFFFFFu64) as u32;
    ov.offset_high = (offset >> 32) as u32;
    ov.h_event = ptr::from_addr_mut::<void>(ev as usize | 1usize);
    let ok = unsafe WriteFile(h, buf, len, null, (&mut ov) as *mut Overlapped);
    if ok == 0 {
        let e = (unsafe GetLastError()) as i32;
        if e != ERROR_IO_PENDING {
            let _ = unsafe CloseHandle(ev);
            return if e > 0 {
                -(e as isize)
            } else {
                -1
            };
        }
    }
    let mut bytes: u32 = 0;
    let res = unsafe GetOverlappedResult(h, (&mut ov) as *mut Overlapped, (&mut bytes) as *mut u32, 1);
    let err = if res == 0 {
        (unsafe GetLastError()) as i32
    } else {
        0
    };
    let _ = unsafe CloseHandle(ev);
    if res != 0 {
        return bytes as isize;
    }
    return if err > 0 {
        -(err as isize)
    } else {
        -1
    };
}
