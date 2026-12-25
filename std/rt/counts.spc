// Runtime Core IR block-execution counter support linked only in `-fblock-counts` builds.
// Maintains flat per-thread counter tables via `__sc_bc_delta`, merges worker tables on exit, and
// writes the profile to `$SC_BLOCK_COUNTS` (`%p` expanded to PID) in `__sc_bc_dump`.

import stdio;
import stdlib;
@platform(macos | ios | linux | android)
import unistd;

// Compiler-emitted per-function descriptor in `__sc_bc_table`.
struct Entry {
    name: *const u8,
    len: usize,
    // Starting word index of the function's counters in the flat counter table.
    offset: usize,
    // Count of instrumented basic blocks for the function.
    blocks: usize,
}

// Intrusive doubly-linked node owning one worker thread's heap-allocated counter table.
// Protected by the global `BC_LOCK` spinlock while linked into `BC_HEAD`.
struct BufNode {
    next: *mut BufNode,
    prev: *mut BufNode,
    buf: *mut u64,
    words: usize,
}

const RELAXED: i32 = 0;
const ACQUIRE: i32 = 1;
const RELEASE: i32 = 2;

extern "C" {
    fn __sc_bc_table() *const Entry;
    fn __sc_bc_len() usize;
    fn __sc_bc_main() *mut u64;
    fn __sc_bc_words() usize;
    fn __sc_bc_set_delta(delta: isize);
    fn __sc_rt_bc_hooks(enter: fn(), exit: fn());
    @import("__sc_atomic_cas_i32")
    fn atomic_cas_i32(p: *mut i32, expected: i32, desired: i32, weak: bool, so: i32, fo: i32) bool;
    @import("__sc_atomic_store_i32")
    fn atomic_store_i32(p: *mut i32, v: i32, mo: i32);
}

extern "C" "stdlib.h" {
    @import("malloc")
    fn c_malloc(n: usize) *mut void;
    @import("calloc")
    fn c_calloc(count: usize, n: usize) *mut void;
    @import("free")
    fn c_free(p: *mut void);
}

@platform(windows)
extern "C" "windows.h" {
    fn GetCurrentProcessId() u32;
}

static mut BC_LOCK: i32 = 0;
static mut BC_HEAD: *mut BufNode = null;

@thread_local
static mut BC_NODE: *mut BufNode = null;

fn bc_lock() {
    while !unsafe atomic_cas_i32(&mut BC_LOCK, 0, 1, false, ACQUIRE, RELAXED) {}
}

fn bc_unlock() {
    unsafe atomic_store_i32(&mut BC_LOCK, 0, RELEASE);
}

fn thread_enter() {
    let words = unsafe __sc_bc_words();
    if words == 0 {
        return;
    }
    let buf = (unsafe c_calloc(words, 8)) as *mut u64;
    if buf == null {
        return;
    }
    let node = (unsafe c_malloc(sizeof(BufNode))) as *mut BufNode;
    if node == null {
        unsafe c_free(buf);
        return;
    }
    bc_lock();
    let head = unsafe BC_HEAD;
    unsafe *node = BufNode { next: head, prev: null, buf: buf, words: words };
    if head != null {
        unsafe (*head).prev = node;
    }
    unsafe BC_HEAD = node;
    bc_unlock();
    unsafe BC_NODE = node;
    let main_ptr = unsafe __sc_bc_main();
    let delta = (buf as usize).wrapping_sub(main_ptr as usize) as isize;
    unsafe __sc_bc_set_delta(delta);
}

fn thread_exit() {
    unsafe __sc_bc_set_delta(0);
    let node = unsafe BC_NODE;
    if node == null {
        return;
    }
    unsafe BC_NODE = null;
    let main_ptr = unsafe __sc_bc_main();
    bc_lock();
    let prev = unsafe (*node).prev;
    let next = unsafe (*node).next;
    if prev != null {
        unsafe (*prev).next = next;
    } else {
        unsafe BC_HEAD = next;
    }
    if next != null {
        unsafe (*next).prev = prev;
    }
    let buf = unsafe (*node).buf;
    let words = unsafe (*node).words;
    for i in 0..words {
        let v = unsafe *(buf + i);
        if v != 0 {
            unsafe *(main_ptr + i) += v;
        }
    }
    bc_unlock();
    unsafe c_free(buf);
    unsafe c_free(node);
}

/// Installs per-thread block-counter hooks before user code spawns worker threads.
@export("__sc_bc_init")
pub fn init() {
    unsafe __sc_rt_bc_hooks(thread_enter, thread_exit);
}

/// Merges thread-local block counters and writes the profile to `$SC_BLOCK_COUNTS` (no-op if unset).
@export("__sc_bc_dump")
pub fn dump() {
    let want_totals = stdlib::getenv("SC_BLOCK_COUNTS") != null;
    let want_blocks = stdlib::getenv("SC_BLOCK_PROFILE") != null;
    if !want_totals && !want_blocks {
        return;
    }
    let main_ptr = unsafe __sc_bc_main();
    bc_lock();
    let mut node = unsafe BC_HEAD;
    while node != null {
        let buf = unsafe (*node).buf;
        let words = unsafe (*node).words;
        for i in 0..words {
            let v = unsafe *(buf + i);
            if v != 0 {
                unsafe *(main_ptr + i) += v;
                unsafe *(buf + i) = 0;
            }
        }
        node = unsafe (*node).next;
    }
    bc_unlock();
    let t = unsafe __sc_bc_table();
    let n = unsafe __sc_bc_len();
    let mut totals = String::new();
    let mut blocks = String::new();
    for k in 0..n {
        let e = unsafe &*(t + k);
        let base = unsafe (main_ptr + e.offset);
        let mut c: u64 = 0;
        for b in 0..e.blocks {
            c += unsafe *(base + b);
        }
        if c != 0 {
            let name = unsafe str::from_raw(e.name, e.len);
            if want_totals {
                totals.push_str(name);
                totals.format_into("\t{}\n", c);
            }
            if want_blocks {
                blocks.push_str(name);
                for b in 0..e.blocks {
                    blocks.format_into(
                        "{}{}",
                        if b == 0 {
                            "\t"
                        } else {
                            " "
                        },
                        unsafe *(base + b),
                    );
                }
                blocks.push_byte(b'\n');
            }
        }
    }
    if want_totals {
        append("SC_BLOCK_COUNTS", &totals);
    }
    if want_blocks {
        append("SC_BLOCK_PROFILE", &blocks);
    }
}

fn append(var: str, text: &String) {
    let v = stdlib::getenv(var);
    if v == null {
        return;
    }
    let tmpl = unsafe str::from_cstr(v);
    let mut path = String::new();
    let mut i: usize = 0;
    while i < tmpl.len() {
        if tmpl.byte_at(i) == b'%' && i + 1 < tmpl.len() && tmpl.byte_at(i + 1) == b'p' {
            path.format_into("{}", process_id());
            i += 2;
        } else {
            path.push_byte(tmpl.byte_at(i));
            i += 1;
        }
    }
    let f = stdio::fopen(&path, "ab");
    if f == null {
        return;
    }
    let _ = unsafe stdio::fwrite(text.as_str().ptr(), 1, text.len(), f);
    let _ = unsafe stdio::fclose(f);
}

@platform(macos | ios | linux | android)
fn process_id() u32 {
    return unistd::getpid() as u32;
}
@platform(windows)
fn process_id() u32 {
    return unsafe GetCurrentProcessId();
}
@platform(wasm)
fn process_id() u32 {
    return 0;
}
