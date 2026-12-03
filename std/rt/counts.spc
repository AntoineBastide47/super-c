// The block counts of a `-fblock-counts` build (`build_system::manifest::CG_BLOCK_COUNTS`): each function
// the compiler lowers counts the executions of each of its Core IR blocks in a counter of its own, and the
// registry of the counters (`__sc_bc_table`, `__sc_bc_len`, `lir::lower::Lower::count_registry`) names
// them. The program's `main` hands `dump` to `atexit`. The loader adds this module to such builds only
// (`Package::rt_counts`).
import stdio;
import stdlib;
@platform(macos | ios | linux | android)
import unistd;

// One function of the registry: its symbol's name and its counter, a word per Core IR block.
struct Entry {
    name: *const u8,
    len: usize,
    count: *const u64,
    blocks: usize,
}

// The registry the compiler defines in the program (`Lower::count_registry`): its entries, sorted by name.
extern "C" {
    fn __sc_bc_table() *const Entry;
    fn __sc_bc_len() usize;
}

@platform(windows)
extern "C" "windows.h" {
    fn GetCurrentProcessId() u32;
}

/// Append `name<TAB>count` for each function that ran, `count` the executions of its blocks, to the file
/// that $SC_BLOCK_COUNTS names, and `name<TAB>c0 c1 ..`, the executions of each of its blocks, to the file
/// that $SC_BLOCK_PROFILE names (a profile `SC_PROFILE_USE` reads), with each `%p` in a name this
/// process's id, so the processes of one run write files of their own. Nothing for a variable not set or
/// a file that does not open.
@export("__sc_bc_dump")
pub fn dump() {
    let want_totals = stdlib::getenv("SC_BLOCK_COUNTS") != null;
    let want_blocks = stdlib::getenv("SC_BLOCK_PROFILE") != null;
    if !want_totals && !want_blocks {
        return;
    }
    let t = unsafe __sc_bc_table();
    let n = unsafe __sc_bc_len();
    let mut totals = String::new();
    let mut blocks = String::new();
    for k in 0..n {
        let e = unsafe &*(t + k);
        let mut c: u64 = 0;
        for b in 0..e.blocks {
            c += unsafe *(e.count + b);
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
                        unsafe *(e.count + b),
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

// Append `text` to the file the variable `var` names, each `%p` in the name this process's id (`dump`).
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
