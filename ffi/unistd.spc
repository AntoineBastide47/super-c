// FFI bindings for <unistd.h>. Import with `import unistd;`. Every call site requires `unsafe` except
// `getpid`, `getppid` and `sleep`. No `usleep`: POSIX 2008 removed it, so glibc and musl do not declare it
// under `_POSIX_C_SOURCE=200809L`; `sc_runtime::sc_rt_sleep_ns` sleeps an OS thread to the nanosecond.
// The block names its backing header, which is what gets `<unistd.h>` included in the emitted C: it is not
// one of the standard headers the runtime prologue carries, so without this the declarations are missing
// and every call compiles as an implicit declaration (an error under C99 and later).

@platform(!windows)
extern "C" "unistd.h" {
    /// read(2): bytes read, 0 at EOF, -1 and errno.
    @trusted
    pub fn read(fd: i32, buf: *mut void, count: usize) isize
        ensures |r| r < 0 || r as usize <= count;
    /// write(2): bytes written (may be short), -1 and errno.
    pub fn write(fd: i32, buf: *const void, count: usize) isize;
    /// Working directory into `buf`; `buf`, or null when `size` is too small.
    pub fn getcwd(buf: *mut char, size: usize) *mut char;
}

// The Windows C runtime counts in `int` and `unsigned int`: a larger request reads or writes less, as
// a short transfer may.
@platform(windows)
extern "C" "unistd.h" {
    @import("read")
    fn c_read(fd: i32, buf: *mut void, count: u32) i32;
    @import("write")
    fn c_write(fd: i32, buf: *const void, count: u32) i32;
    @import("getcwd")
    fn c_getcwd(buf: *mut char, size: i32) *mut char;
}

@platform(windows)
extern "C" "io.h" {
    @import("_commit")
    fn c_commit(fd: i32) i32;
}

/// read(2): bytes read, 0 at EOF, -1 and errno.
@platform(windows)
pub unsafe fn read(fd: i32, buf: *mut void, count: usize) isize {
    return c_read(fd, buf, count.min(0x7FFFFFFF) as u32) as isize;
}
/// write(2): bytes written (may be short), -1 and errno.
@platform(windows)
pub unsafe fn write(fd: i32, buf: *const void, count: usize) isize {
    return c_write(fd, buf, count.min(0x7FFFFFFF) as u32) as isize;
}
/// Working directory into `buf`; `buf`, or null when `size` is too small.
@platform(windows)
pub unsafe fn getcwd(buf: *mut char, size: usize) *mut char {
    return c_getcwd(buf, size.min(0x7FFFFFFF) as i32);
}
/// Flush this file's writes to disk (`_commit` on Windows); 0 or -1.
@platform(windows)
pub unsafe fn fsync(fd: i32) i32 {
    return c_commit(fd);
}

extern "C" "unistd.h" {
    /// close(2); 0 or -1 and errno.
    pub fn close(fd: i32) i32;
    /// Duplicate a descriptor onto the lowest free number; -1 on failure.
    pub fn dup(fd: i32) i32;
    /// Duplicate `oldfd` onto `newfd`, closing `newfd` first; -1 on failure.
    pub fn dup2(oldfd: i32, newfd: i32) i32;

    /// This process's id.
    @unsafe(safe)
    pub fn getpid() i32;

    /// Change the working directory; 0 or -1.
    pub fn chdir(path: *const char) i32;
}

// POSIX-only calls absent on Windows or backed by CRT functions with incompatible signatures (`_pipe` takes
// 3 arguments, `_sleep` takes milliseconds and returns void).
@platform(!windows)
extern "C" "unistd.h" {
    /// Flush this file's writes all the way to the device and wait for it. The blocking syscall that
    /// blocks: a page-cache write returns immediately, this does not.
    pub fn fsync(fd: i32) i32;
    /// Create a pipe: `fds[0]` read end, `fds[1]` write end; 0 or -1.
    pub fn pipe(fds: *mut i32) i32;
    /// The parent process's id.
    @unsafe(safe)
    pub fn getppid() i32;
    /// Fork: 0 in the child, the child's pid in the parent, -1 on failure.
    pub fn fork() i32;
    /// Replace the process image, PATH-searching `file`; returns only on failure (-1).
    pub fn execvp(file: *const char, argv: *const *const char) i32;
    /// Sleep whole seconds; the seconds left if interrupted.
    @unsafe(safe)
    pub fn sleep(seconds: u32) u32;
}
