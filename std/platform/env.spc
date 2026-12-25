// Process environment access: read, modify, remove, and snapshot environment variables.
// Returned strings are copies isolated from subsequent mutations; mutating calls (`set`, `unset`)
// are `unsafe` because POSIX `setenv`/`unsetenv` race with concurrent `getenv` reads.

import std::platform::error;
import std::platform::path;
import string as cstring;

@platform(!windows)
extern "C" "stdlib.h" {
    fn setenv(name: *const char, value: *const char, overwrite: i32) i32;
    fn unsetenv(name: *const char) i32;
    @import("getenv")
    fn c_getenv(name: *const char) *const char;
}

@platform(macos | ios)
extern "C" "crt_externs.h" {
    fn _NSGetEnviron() *mut *mut *mut char;
}
@platform(linux)
extern "C" "unistd.h" {
    @import("__environ")
    static mut c_environ: *mut *mut char;
}
@platform(android)
extern "C" "unistd.h" {
    @import("environ")
    static mut c_environ: *mut *mut char;
}
@platform(wasm)
extern "C" "wasi/libc-environ.h" {
    fn __wasilibc_get_environ() *mut *mut char;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetEnvironmentVariableW(name: *const u16, buf: *mut u16, size: u32) u32;
    fn GetEnvironmentStringsW() *mut u16;
    fn FreeEnvironmentStringsW(block: *mut u16) i32;
    fn GetLastError() u32;
    fn SetLastError(code: u32);
    const ERROR_ENVVAR_NOT_FOUND: u32 = 203;
}

@platform(windows)
extern "C" "stdlib.h" {
    fn _wputenv_s(name: *const u16, value: *const u16) i32;
}

/// Owned snapshot of all process environment entries stored as NUL-terminated `NAME=VALUE` bytes.
pub struct Vars {
    text: String,
}

/// Iterator yielding `(name, value)` slices borrowed from a [`Vars`] snapshot in environment order.
pub struct VarIter<'a> {
    text: str<'a>,
    pos: usize,
}

/// Returns a copy of environment variable `name`, or `None` if unset.
///
/// Errors: Returns `InvalidInput` if `name` is empty or contains `'='` or NUL.
@platform(!windows)
pub fn get(name: str) Result<Option<String>, IoError> {
    let np = check_name(name, IoOp::GetEnv)?;
    let v = unsafe c_getenv(np.ptr());
    if v == null {
        return Ok(None);
    }
    return Ok(Some(unsafe String::from_cstr(v)));
}
/// Returns a UTF-8 copy of environment variable `name`, or `None` if unset.
///
/// Errors: Returns `InvalidInput` for an invalid name or `InvalidData` for ill-formed UTF-16.
@platform(windows)
pub fn get(name: str) Result<Option<String>, IoError> {
    let np = check_name(name, IoOp::GetEnv)?;
    let mut small: [u16; 512] = [0; 512];
    let mut big = Vector::<u16>::new();
    let mut cap: u32 = 512;
    let mut buf: *mut u16 = &mut small[0];
    for _ in 0..4 {
        unsafe SetLastError(0);
        let n = unsafe GetEnvironmentVariableW(np.ptr(), buf, cap);
        if n == 0 {
            let e = unsafe GetLastError();
            if e == ERROR_ENVVAR_NOT_FOUND {
                return Ok(None);
            }
            if e != 0 {
                return Err(error::code_error(e as i32, IoOp::GetEnv));
            }
        }
        if n < cap {
            let mut out = String::new();
            path::push_wide(&mut out, unsafe Slice::<u16> { ptr: buf, len: n as usize }, false, IoOp::GetEnv)?;
            return Ok(Some(out));
        }
        big.clear();
        big.resize_default(n as usize);
        cap = n;
        buf = big.index_range_mut(0..n as usize).as_mut_ptr();
    }
    return Err(IoError::new(IoErrorKind::Other, IoOp::GetEnv));
}

/// Sets environment variable `name` to `value`.
///
/// Errors: Returns `InvalidInput` if `name` is empty/contains `'='` or either string contains NUL.
///
/// Safety: No other thread may concurrently read or mutate the process environment.
@platform(!windows)
pub unsafe fn set(name: str, value: str) Result<Unit, IoError> {
    let n = check_name(name, IoOp::SetEnv)?;
    let v = path::native(value, IoOp::SetEnv)?;
    if setenv(n.ptr(), v.ptr(), 1) != 0 {
        return Err(error::last_error(IoOp::SetEnv));
    }
    return Ok(Unit {});
}
/// Sets environment variable `name` to `value` (an empty `value` removes the variable on Windows).
///
/// Errors: Returns `InvalidInput` for invalid inputs or OS errors from `_wputenv_s`.
///
/// Safety: No other thread may concurrently read or mutate the process environment.
@platform(windows)
pub unsafe fn set(name: str, value: str) Result<Unit, IoError> {
    let n = check_name(name, IoOp::SetEnv)?;
    let v = path::native(value, IoOp::SetEnv)?;
    return crt_result(_wputenv_s(n.ptr(), v.ptr()), IoOp::SetEnv);
}

/// Removes environment variable `name`.
///
/// Errors: Returns `InvalidInput` if `name` is empty or contains `'='` or NUL.
///
/// Safety: No other thread may concurrently read or mutate the process environment.
@platform(!windows)
pub unsafe fn unset(name: str) Result<Unit, IoError> {
    let n = check_name(name, IoOp::UnsetEnv)?;
    if unsetenv(n.ptr()) != 0 {
        return Err(error::last_error(IoOp::UnsetEnv));
    }
    return Ok(Unit {});
}
/// Removes environment variable `name`.
///
/// Errors: Returns `InvalidInput` for invalid names or OS errors from `_wputenv_s`.
///
/// Safety: No other thread may concurrently read or mutate the process environment.
@platform(windows)
pub unsafe fn unset(name: str) Result<Unit, IoError> {
    let n = check_name(name, IoOp::UnsetEnv)?;
    let empty: [u16; 1] = [0];
    return crt_result(_wputenv_s(n.ptr(), &empty[0]), IoOp::UnsetEnv);
}

/// Captures a snapshot of all process environment variables in a single contiguous buffer.
@platform(!windows)
pub fn vars() Result<Vars, IoError> {
    let mut text = String::new();
    let mut p = unsafe environ();
    while p != null && unsafe *p != null {
        let e = unsafe *p;
        text.push_bytes(unsafe Slice::<u8> { ptr: e as *const u8, len: cstring::strlen(e) });
        text.push_byte(0);
        p = unsafe (p + 1);
    }
    return Ok(Vars::adopt(text));
}
/// Captures a UTF-8 snapshot of all process environment variables in a single contiguous buffer.
///
/// Errors: Returns `InvalidData` if any environment entry contains unpaired UTF-16 surrogates.
@platform(windows)
pub fn vars() Result<Vars, IoError> {
    let block = unsafe GetEnvironmentStringsW();
    if block == null {
        return Err(error::last_error(IoOp::GetEnv));
    }
    let mut text = String::new();
    let mut p: *const u16 = block;
    let mut bad = false;
    while unsafe *p != 0 {
        let entry = unsafe path::wide_view(p);
        bad = bad || path::push_wide(&mut text, entry, false, IoOp::GetEnv).is_err();
        text.push_byte(0);
        p = unsafe (p + entry.len() + 1);
    }
    unsafe FreeEnvironmentStringsW(block);
    if bad {
        return Err(IoError::new(IoErrorKind::InvalidData, IoOp::GetEnv));
    }
    return Ok(Vars::adopt(text));
}

/// Returns the C library's NULL-terminated `environ` pointer array.
///
/// Safety: No other thread may mutate the process environment while the caller reads the array.
@platform(macos | ios)
pub unsafe fn environ() *const *mut char {
    return *_NSGetEnviron();
}
/// Returns the C library's NULL-terminated `environ` pointer array.
///
/// Safety: No other thread may mutate the process environment while the caller reads the array.
@platform(linux | android)
pub unsafe fn environ() *const *mut char {
    return c_environ;
}
/// Returns the C library's NULL-terminated `environ` pointer array.
///
/// Safety: No other thread may mutate the process environment while the caller reads the array.
@platform(wasm)
pub unsafe fn environ() *const *mut char {
    return __wasilibc_get_environ();
}

fn check_name(name: str, op: IoOp) Result<path::NativePath, IoError> {
    if name.len() == 0 || name.find_byte(b'=') >= 0 {
        return Err(IoError::new(IoErrorKind::InvalidInput, op));
    }
    return path::native(name, op);
}

@platform(windows)
fn crt_result(rc: i32, op: IoOp) Result<Unit, IoError> {
    if rc == 0 {
        return Ok(Unit {});
    }
    let kind = if rc == 22 {
        IoErrorKind::InvalidInput
    } else {
        IoErrorKind::OutOfMemory
    };
    return Err(IoError { kind: kind, code: rc, op: op });
}

extend Vars {
    const fn adopt(text: String) Vars {
        return Vars { text: text };
    }
    /// Returns an iterator yielding `(name, value)` views into this snapshot.
    pub const fn iter(self: &Vars) VarIter {
        return VarIter::start(&self.text);
    }
}

extend<'a> VarIter<'a> {
    const fn start(text: str<'a>) VarIter<'a> {
        return VarIter::<'a> { text: text, pos: 0 };
    }
    /// Returns the next `(name, value)` pair, or `None` after the final entry.
    pub const fn next(self: &mut VarIter<'a>) Option<(str<'a>, str<'a>)> {
        if self.pos >= self.text.len() {
            return None;
        }
        let start = self.pos;
        let mut end = start;
        while self.text.byte_at(end) != 0 {
            end += 1;
        }
        self.pos = end + 1;
        let mut eq = start + 1;
        while eq < end && self.text.byte_at(eq) != b'=' {
            eq += 1;
        }
        let name = self.text.slice(start, eq.min(end));
        let value = if eq < end {
            self.text.slice(eq + 1, end)
        } else {
            ""
        };
        return Some((name, value));
    }
}
