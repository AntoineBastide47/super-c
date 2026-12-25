// Operating-system cryptographic entropy source for keys, nonces, and hash seeds.
// Uses `getrandom` (Linux), `arc4random_buf` (macOS/iOS/Android), `BCryptGenRandom` (Windows),
// or WASI `random_get`; fails explicitly rather than falling back to predictable bytes.

import std::platform::error;

@platform(linux)
extern "C" "sys/random.h" {
    fn getrandom(buf: *mut void, n: usize, flags: u32) isize;
}

@platform(macos | ios | android)
extern "C" {
    fn arc4random_buf(buf: *mut void, n: usize);
}

@platform(windows)
extern "C" "windows.h" {}

@platform(windows)
@link("bcrypt")
extern "C" "bcrypt.h" {
    fn BCryptGenRandom(alg: *mut void, buf: *mut u8, n: u32, flags: u32) i32;
    const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 2;
}

@platform(wasm)
extern "C" "wasi/api.h" {
    @import("__wasi_random_get")
    fn wasi_random_get(buf: *mut u8, n: usize) u16;
}

/// Fills `buf` with cryptographically secure random bytes from Linux `getrandom`.
///
/// Errors: Returns [`IoError`] if the OS generator fails; on error, `buf` contents are unspecified.
@platform(linux)
pub fn fill(buf: []mut u8) Result<Unit, IoError>
    panics if false
{
    let mut off: usize = 0;
    while off < buf.len()
        invariant off <= buf.len()
    {
        let rem = buf.len() - off;
        let r = unsafe getrandom(buf.as_mut_ptr() + off, rem, 0);
        if r < 0 {
            if error::interrupted() {
                continue;
            }
            return Err(error::last_error(IoOp::Entropy));
        }
        let got = r as usize;
        if got > rem {
            break;
        }
        off += got;
    }
    return Ok(Unit {});
}
/// Fills `buf` with cryptographically secure random bytes from `arc4random_buf`.
@platform(macos | ios | android)
pub fn fill(buf: []mut u8) Result<Unit, IoError>
    panics if false
{
    unsafe arc4random_buf(buf.as_mut_ptr(), buf.len());
    return Ok(Unit {});
}
/// Fills `buf` with cryptographically secure random bytes from `BCryptGenRandom`.
///
/// Errors: Returns [`IoError`] if the CNG call fails; on error, `buf` contents are unspecified.
@platform(windows)
pub fn fill(buf: []mut u8) Result<Unit, IoError>
    panics if false
{
    let mut off: usize = 0;
    while off < buf.len()
        invariant off <= buf.len()
    {
        let n = (buf.len() - off).min(1 << 30);
        let st = unsafe BCryptGenRandom(null, buf.as_mut_ptr() + off, n as u32, BCRYPT_USE_SYSTEM_PREFERRED_RNG);
        if st != 0 {
            return Err(IoError { kind: Other, code: st, op: Entropy });
        }
        off += n;
    }
    return Ok(Unit {});
}
/// Fills `buf` with cryptographically secure random bytes from WASI `random_get`.
///
/// Errors: Returns [`IoError`] if the host call fails; on error, `buf` contents are unspecified.
@platform(wasm)
pub fn fill(buf: []mut u8) Result<Unit, IoError>
    panics if false
{
    let e = unsafe wasi_random_get(buf.as_mut_ptr(), buf.len());
    if e != 0 {
        return Err(error::code_error(e, IoOp::Entropy));
    }
    return Ok(Unit {});
}
