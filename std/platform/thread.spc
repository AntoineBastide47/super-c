// OS thread creation/joining, dynamic thread-local storage (`TlsKey`), and futex-style parking
// over the `sc_runtime` substrate. On single-threaded WASI, `spawn` returns `Unsupported` and
// `TlsKey` stores a single pointer slot.

import atomic;
import sc_runtime;
@platform(wasm)
import stdlib;
import std::platform::error;

@platform(macos | ios | linux | android)
extern "C" "pthread.h" {
    @platform(macos | ios)
    @layout(8, 8)
    type pthread_key_t;
    @platform(linux | android)
    @layout(4, 4)
    type pthread_key_t;
    fn pthread_key_create(key: *mut pthread_key_t, destructor: fn(*mut void)) i32;
    fn pthread_key_delete(key: pthread_key_t) i32;
    fn pthread_getspecific(key: pthread_key_t) *mut void;
    fn pthread_setspecific(key: pthread_key_t, value: *const void) i32;
}

@platform(windows)
extern "C" "windows.h" {
    fn TlsAlloc() u32;
    fn TlsFree(index: u32) i32;
    fn TlsGetValue(index: u32) *mut void;
    fn TlsSetValue(index: u32, value: *mut void) i32;
    const TLS_OUT_OF_INDEXES: u32 = 0xFFFFFFFF;
}

/// Owning handle to a running OS thread; `join` waits for completion, while dropping detaches it.
@no_const
pub struct Thread {
    handle: *mut void,
}

/// Dynamic thread-local pointer slot (initially `null` on each thread).
///
/// Ownership: Dropping releases the key slot without freeing values stored by threads.
@no_const
pub struct TlsKey {
    slot: KeySlot,
}

@platform(wasm)
struct WasmTlsSlot {
    pub idx: u32,
    pub gen: u32,
}

@platform(wasm)
struct WasmTlsTable {
    pub vals: [*mut void; 256],
    pub gens: [u32; 256],
}

@platform(wasm)
const WASM_TLS_MAX: usize = 256;
@platform(wasm)
static mut WASM_TLS_STATE: [i32; 256] = [0i32; 256];
@platform(wasm)
@thread_local
static mut WASM_TLS_TABLE: *mut WasmTlsTable = null;

@platform(macos | ios | linux | android)
type KeySlot = pthread_key_t;
@platform(windows)
type KeySlot = u32;
@platform(wasm)
type KeySlot = WasmTlsSlot;

// Function-pointer to `*mut void` bit-cast overlay for passing `pthread_key_create` destructors across FFI.
@platform(macos | ios | linux | android)
union KeyDestructor {
    pub f: fn(*mut void),
    pub p: *mut void,
}

/// Starts an OS thread running `entry(arg)`.
///
/// Errors: Returns [`IoError`] if OS thread creation fails.
///
/// Safety: `arg` must remain valid and safe to access from the spawned thread until `entry` finishes.
@platform(!wasm)
pub unsafe fn spawn(entry: fn(*mut void) *mut void, arg: *mut void) Result<Thread, IoError>
    requires pre_of(entry, arg)
    panics if true
{
    let mut h: *mut void = null;
    let rc = sc_runtime::sc_rt_thread_create(&mut h, entry, arg);
    if rc != 0 {
        return Err(thread_error(rc, IoOp::ThreadCreate));
    }
    return Ok(Thread::adopt(h));
}
@platform(wasm)
const WASM_THREADED: bool = (TARGET_FEATURES[0] >> 61 & 1) != 0;

@platform(wasm)
const fn wasm_threaded() bool {
    return WASM_THREADED;
}

/// Starts a WASI thread when compiled with `+atomics`, or returns `Unsupported` on single-threaded WASI.
///
/// Safety: Matches the cross-platform `spawn` contract.
@platform(wasm)
pub unsafe fn spawn(entry: fn(*mut void) *mut void, arg: *mut void) Result<Thread, IoError>
    requires pre_of(entry, arg)
    panics if true
{
    if !wasm_threaded() {
        return Err(error::unsupported(IoOp::ThreadCreate));
    }
    let mut h: *mut void = null;
    let rc = sc_runtime::sc_rt_thread_create(&mut h, entry, arg);
    if rc != 0 {
        return Err(thread_error(rc, IoOp::ThreadCreate));
    }
    return Ok(Thread::adopt(h));
}

@platform(!windows)
const fn thread_error(rc: i32, op: IoOp) IoError {
    return error::code_error(rc, op);
}
@platform(windows)
fn thread_error(_rc: i32, op: IoOp) IoError {
    return error::last_error(op);
}

/// Yields the remainder of the calling OS thread's time slice to the scheduler.
pub fn yield_now() {
    sc_runtime::sc_rt_thread_yield();
}

/// Blocks the calling OS thread while `*word == expected`, up to `timeout_ns` (`< 0` = infinite).
///
/// Spurious wakeups may occur; callers must re-check their condition in a loop.
///
/// Safety: `word` must be valid and properly aligned for atomic `i32` access during the call.
pub unsafe fn park(word: *mut i32, expected: i32, timeout_ns: i64) {
    sc_runtime::sc_rt_park(word, expected, timeout_ns);
}

/// Wakes one OS thread parked on `word` without dereferencing `word`.
///
/// Safety: Caller must publish the updated state to `*word` before calling.
pub unsafe fn unpark_one(word: *mut i32) {
    sc_runtime::sc_rt_unpark_one(word);
}

/// Wakes all OS threads parked on `word` without dereferencing `word`.
///
/// Safety: Caller must publish the updated state to `*word` before calling.
pub unsafe fn unpark_all(word: *mut i32) {
    sc_runtime::sc_rt_unpark_all(word);
}

extend Thread {
    fn adopt(handle: *mut void) Thread {
        return Thread { handle: handle };
    }
    /// Blocks until the thread exits and releases its OS handle.
    ///
    /// Errors: Returns [`IoError`] if joining fails.
    pub fn join(self: Thread) Result<Unit, IoError> {
        let h = self.handle;
        forget(self);
        let rc = unsafe sc_runtime::sc_rt_thread_join(h);
        if rc != 0 {
            let _ = unsafe sc_runtime::sc_rt_thread_detach(h);
            return Err(thread_error(rc, IoOp::ThreadJoin));
        }
        return Ok(Unit {});
    }
}

extend Thread as Free {
    pub fn free(self: &mut Thread) {
        if unsafe sc_runtime::sc_rt_thread_detach(self.handle) != 0 {
            panic("thread: the handle names no joinable thread");
        }
    }
}

extend TlsKey {
    /// Allocates a new thread-local slot initialized to `null` on all threads.
    ///
    /// Errors: Returns `LimitExceeded` if no POSIX TLS keys remain.
    @platform(macos | ios | linux | android)
    pub fn new() Result<TlsKey, IoError> {
        let mut k = unsafe zeroed::<pthread_key_t>();
        let rc = unsafe pthread_key_create(&mut k, KeyDestructor { p: null }.f);
        if rc != 0 {
            return Err(error::code_error(rc, IoOp::ThreadLocal));
        }
        return Ok(TlsKey { slot: k });
    }
    /// Allocates a new Win32 TLS index initialized to `null` on all threads.
    ///
    /// Errors: Returns `LimitExceeded` if `TlsAlloc` fails.
    @platform(windows)
    pub fn new() Result<TlsKey, IoError> {
        let i = unsafe TlsAlloc();
        if i == TLS_OUT_OF_INDEXES {
            return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::ThreadLocal));
        }
        return Ok(TlsKey { slot: i });
    }
    /// Allocates a thread-local slot on WASI backed by per-thread TLS storage.
    @platform(wasm)
    pub fn new() Result<TlsKey, IoError> {
        for i in 0..WASM_TLS_MAX {
            loop {
                let st = unsafe atomic::load_i32(&WASM_TLS_STATE[i], 1);
                if (st & 1) != 0 {
                    break;
                }
                let mut g = (st as u32 >> 1) + 1;
                if g == 0 || g >= 0x40000000 {
                    g = 1;
                }
                let next = (g << 1 | 1) as i32;
                if unsafe atomic::cas_i32(&mut WASM_TLS_STATE[i], st, next, false, 3, 0) {
                    return Ok(TlsKey { slot: WasmTlsSlot { idx: i as u32, gen: g } });
                }
            }
        }
        return Err(IoError::new(IoErrorKind::LimitExceeded, IoOp::ThreadLocal));
    }

    /// Returns the calling thread's pointer value in this slot.
    @platform(macos | ios | linux | android)
    pub fn get(self: &TlsKey) *mut void {
        return unsafe pthread_getspecific(self.slot);
    }
    /// Returns the calling thread's pointer value in this slot.
    @platform(windows)
    pub fn get(self: &TlsKey) *mut void {
        return unsafe TlsGetValue(self.slot);
    }
    /// Returns the calling thread's pointer value in this slot on WASI.
    @platform(wasm)
    pub fn get(self: &TlsKey) *mut void {
        let t = unsafe WASM_TLS_TABLE;
        if t == null {
            return null;
        }
        let i = self.slot.idx as usize;
        if unsafe (*t).gens[i] != self.slot.gen {
            return null;
        }
        return unsafe (*t).vals[i];
    }

    /// Sets the calling thread's pointer value in this slot.
    ///
    /// Errors: Returns `OutOfMemory` if the OS cannot allocate thread-local storage.
    @platform(macos | ios | linux | android)
    pub fn set(self: &mut TlsKey, value: *mut void) Result<Unit, IoError> {
        let rc = unsafe pthread_setspecific(self.slot, value);
        if rc != 0 {
            return Err(error::code_error(rc, IoOp::ThreadLocal));
        }
        return Ok(Unit {});
    }
    /// Sets the calling thread's pointer value in this slot.
    ///
    /// Errors: Returns [`IoError`] if `TlsSetValue` fails.
    @platform(windows)
    pub fn set(self: &mut TlsKey, value: *mut void) Result<Unit, IoError> {
        if unsafe TlsSetValue(self.slot, value) == 0 {
            return Err(error::last_error(IoOp::ThreadLocal));
        }
        return Ok(Unit {});
    }
    /// Sets the calling thread's pointer value in this slot on WASI.
    ///
    /// Errors: Returns `OutOfMemory` if allocating the calling thread's TLS table fails.
    @platform(wasm)
    pub fn set(self: &mut TlsKey, value: *mut void) Result<Unit, IoError> {
        let mut t = unsafe WASM_TLS_TABLE;
        if t == null {
            t = (unsafe stdlib::calloc(1, sizeof(WasmTlsTable))) as *mut WasmTlsTable;
            if t == null {
                return Err(IoError::new(IoErrorKind::OutOfMemory, IoOp::ThreadLocal));
            }
            unsafe WASM_TLS_TABLE = t;
        }
        let i = self.slot.idx as usize;
        unsafe (*t).gens[i] = self.slot.gen;
        unsafe (*t).vals[i] = value;
        return Ok(Unit {});
    }
}

extend TlsKey as Free {
    @platform(macos | ios | linux | android)
    pub fn free(self: &mut TlsKey) {
        let _ = unsafe pthread_key_delete(self.slot);
    }
    @platform(windows)
    pub fn free(self: &mut TlsKey) {
        let _ = unsafe TlsFree(self.slot);
    }
    @platform(wasm)
    pub fn free(self: &mut TlsKey) {
        let i = self.slot.idx as usize;
        let cleared = (self.slot.gen << 1) as i32;
        unsafe atomic::store_i32(&mut WASM_TLS_STATE[i], cleared, 2);
    }
}

/// Releases the calling thread's lazy [`TlsKey`] backing table on WASI thread exit.
@platform(wasm)
@export("sc_wasm_thread_tls_cleanup")
pub fn wasm_thread_tls_cleanup() {
    let t = unsafe WASM_TLS_TABLE;
    if t != null {
        unsafe WASM_TLS_TABLE = null;
        unsafe stdlib::free(t);
    }
}
