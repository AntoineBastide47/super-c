// C ABI facade (`superc_*` exports and versioned `TableV1` dispatch table) for the Compiler API.
// Every exported function returns `0` on success or `Code as i32 + 1` on error (detailed message via
// `superc_session_error`). Strings are `(ptr, len)` UTF-8 pairs; result handles (`Res`) own all
// backing string storage returned by `superc_result_text` / `superc_result_item` until `superc_result_free`.
import api::errors as *;
import api::session as ses;
import api::syntax as syn;
import api::semantic as sem;
import api::source as *;
import utils::diag_codes as dc;

/// Version number of `TableV1` accepted by `superc_api_table`.
pub const TABLE_V1: u32 = 1;

/// Opaque heap-allocated session handle returned by `superc_session_open_*` and freed by `superc_session_free`.
pub struct Handle {
    s: ses::Session,
    err: String,
}

// Owned backing record for one item inside a `Res` handle; exposed to C via `CItem` views.
struct ResItem {
    pub file: String, // UTF-8 file path borrowed by `CItem.file`
    pub start: u32, // inclusive UTF-8 byte start offset
    pub end: u32, // exclusive UTF-8 byte end offset
    pub severity: u32, // diagnostic severity code (0 for location-only results)
    pub code: u32, // numeric diagnostic code (0 for location-only results)
    pub text: String, // diagnostic message or symbol name borrowed by `CItem.text`
}

/// Opaque heap-allocated result handle owning text and item strings until `superc_result_free`.
pub struct Res {
    text: String,
    items: Vector<ResItem>,
}

/// C-ABI diagnostic or location record populated by `superc_result_item`.
/// Caller must initialize `size >= sizeof(CItem)` before calling; string pointers borrow `Res`.
pub struct CItem {
    /// Struct byte size; caller sets `>= sizeof(CItem)` before the call, callee writes `sizeof(CItem)`.
    pub size: u32,
    /// Packed `API_VERSION` written by `superc_result_item`.
    pub api_version: u32,
    /// Pointer to non-NUL-terminated UTF-8 file path bytes borrowing `Res` until `superc_result_free`.
    pub file: *const u8,
    /// Byte length of `file`.
    pub file_len: usize,
    /// Inclusive UTF-8 byte offset of the item span start in `file`.
    pub start: u32,
    /// Exclusive UTF-8 byte offset of the item span end in `file`.
    pub end: u32,
    /// Severity code (`SEV_ERROR` = 1, `SEV_WARNING` = 2), or `0` for non-diagnostic location items.
    pub severity: u32,
    /// Stable diagnostic code passed to `superc_code_name`, or `0` when uncoded.
    pub code: u32,
    /// Pointer to non-NUL-terminated UTF-8 message or symbol name bytes borrowing `Res`.
    pub text: *const u8,
    /// Byte length of `text`.
    pub text_len: usize,
}

const fn status(code: Code) i32 {
    return code as i32 + 1;
}

const fn view<'a>(p: *const u8, n: usize) str<'a> {
    if p == null || n == 0 {
        return "";
    }
    return unsafe str::from_raw(p, n);
}

fn to_heap<T>(v: T) *mut T {
    let mut g = Global {};
    let p = (unsafe g.alloc(sizeof(T), alignof(T))) as *mut T;
    unsafe p[0] = v;
    return p;
}

@trusted
lemma c_handle<T>(p: *mut T)
    ensures p == null || Global::owns(p, sizeof(T), alignof(T));

fn from_heap<T>(p: *mut T) T
    requires Global::owns(p, sizeof(T), alignof(T))
{
    let v = unsafe p[0];
    let mut g = Global {};
    unsafe g.dealloc(p, sizeof(T), alignof(T));
    return v;
}

fn fail(h: *mut Handle, e: ApiError) i32 {
    unsafe (*h).err.clear();
    unsafe (*h).err.push_str(&e.message);
    return status(e.code);
}

fn give(out: *mut *mut Res, text: String, items: Vector<ResItem>) i32 {
    unsafe *out = to_heap(Res { text: text, items: items });
    return 0;
}

fn current(h: *mut Handle, gen: u64) i32 {
    if h == null {
        return status(Code::InvalidArgument);
    }
    if unsafe (*h).s.revision() != gen {
        return fail(h, ApiError::new(Code::StaleHandle, "the generation is not the session's current one"));
    }
    return 0;
}

/// Return `API_VERSION` (`superc_api_version`).
@export("superc_api_version")
pub const fn api_version() u32 {
    return API_VERSION;
}

/// Open a single-file session for `path` using `std_dir`, writing the new handle to `*out` (`superc_session_open_file`).
@export("superc_session_open_file")
pub fn session_open_file(path: *const u8, path_len: usize, std_dir: *const u8, std_len: usize, out: *mut *mut Handle) i32 {
    if out == null {
        return status(Code::InvalidArgument);
    }
    return switch ses::Session::open_file(view(path, path_len), ses::Config::host(view(std_dir, std_len))) {
        Ok(s) => {
            unsafe *out = to_heap(Handle { s: s, err: String::new() });
            0
        },
        Err(e) => status(e.code),
    };
}

/// Open a `build.toml` project session rooted at `dir`, writing the new handle to `*out` (`superc_session_open_project`).
@export("superc_session_open_project")
pub fn session_open_project(dir: *const u8, dir_len: usize, std_dir: *const u8, std_len: usize, out: *mut *mut Handle) i32 {
    if out == null {
        return status(Code::InvalidArgument);
    }
    return switch ses::Session::open_project(view(dir, dir_len), ses::Config::host(view(std_dir, std_len))) {
        Ok(s) => {
            unsafe *out = to_heap(Handle { s: s, err: String::new() });
            0
        },
        Err(e) => status(e.code),
    };
}

/// Free a session handle opened by `superc_session_open_*`; null is a no-op (`superc_session_free`).
@export("superc_session_free")
pub fn session_free(h: *mut Handle) {
    c_handle(h);
    if h != null {
        let _ = from_heap(h);
    }
}

/// Return the current session revision counter, or `0` if `h` is null (`superc_session_generation`).
@export("superc_session_generation")
pub const fn session_generation(h: *const Handle) u64 {
    if h == null {
        return 0;
    }
    return unsafe (*h).s.revision();
}

/// Set an in-memory text overlay for `path` on `h` and optionally write its version to `*version` (`superc_session_set_text`).
@export("superc_session_set_text")
pub fn session_set_text(
    h: *mut Handle,
    path: *const u8,
    path_len: usize,
    text: *const u8,
    text_len: usize,
    version: *mut i64,
) i32 {
    if h == null {
        return status(Code::InvalidArgument);
    }
    let v = unsafe (*h).s.set_text(view(path, path_len), view(text, text_len));
    if version != null {
        unsafe *version = v;
    }
    return 0;
}

/// Run semantic analysis on `h` for its current inputs (`superc_session_check`).
@export("superc_session_check")
pub fn session_check(h: *mut Handle) i32 {
    if h == null {
        return status(Code::InvalidArgument);
    }
    return switch unsafe (*h).s.check() {
        Ok(_) => 0,
        Err(e) => fail(h, e),
    };
}

/// Return the last error message recorded on `h` in `*out` (`superc_session_error`).
@export("superc_session_error")
pub fn session_error(h: *mut Handle, out: *mut *mut Res) i32 {
    if h == null || out == null {
        return status(Code::InvalidArgument);
    }
    return give(out, unsafe (*h).err.clone(), Vector::<ResItem>::new());
}

/// Return all diagnostics for generation `gen` in `*out`, or `StaleHandle` on mismatch (`superc_session_diagnostics`).
@export("superc_session_diagnostics")
pub fn session_diagnostics(h: *mut Handle, gen: u64, out: *mut *mut Res) i32 {
    let st = current(h, gen);
    if st != 0 || out == null {
        return pick_status(st);
    }
    let mut items = Vector::<ResItem>::new();
    switch unsafe (*h).s.diagnostics() {
        Ok(ds) => {
            for d in ds {
                items.push(
                    ResItem {
                        file: String::from_str(d.file()),
                        start: d.start(),
                        end: d.end(),
                        severity: d.severity(),
                        code: d.code(),
                        text: String::from_str(d.message()),
                    },
                );
            }
        },
        Err(e) => {
            return fail(h, e);
        },
    }
    return give(out, String::new(), items);
}

const fn pick_status(st: i32) i32 {
    if st != 0 {
        return st;
    }
    return status(Code::InvalidArgument);
}

/// Query the symbol signature (result text) and definition location (item 0) at `offset` in `file` (`superc_session_symbol_at`).
@export("superc_session_symbol_at")
pub fn session_symbol_at(h: *mut Handle, gen: u64, file: *const u8, file_len: usize, offset: u32, out: *mut *mut Res) i32 {
    let st = current(h, gen);
    if st != 0 || out == null {
        return pick_status(st);
    }
    let mut items = Vector::<ResItem>::new();
    let mut sig = String::new();
    switch sem::symbol_at(unsafe &(*h).s, view(file, file_len), offset) {
        Ok(Some(y)) => {
            sig = y.signature();
            if let Some(l) = y.location() {
                items.push(
                    ResItem { file: l.file.clone(), start: l.start, end: l.end, text: String::from_str(y.name()) },
                );
            }
        },
        Ok(None) => {},
        Err(e) => {
            return fail(h, e);
        },
    }
    return give(out, sig, items);
}

/// Return all reference locations (including declaration) for the symbol at `offset` in `file` (`superc_session_references`).
@export("superc_session_references")
pub fn session_references(h: *mut Handle, gen: u64, file: *const u8, file_len: usize, offset: u32, out: *mut *mut Res) i32 {
    let st = current(h, gen);
    if st != 0 || out == null {
        return pick_status(st);
    }
    let opts = ses::RequestOptions::none();
    let mut items = Vector::<ResItem>::new();
    switch sem::references_at(unsafe &mut (*h).s, view(file, file_len), offset, true, &opts) {
        Ok(ls) => {
            for i in 0..ls.len() {
                items.push(ResItem { file: ls[i].file.clone(), start: ls[i].start, end: ls[i].end });
            }
        },
        Err(e) => {
            return fail(h, e);
        },
    }
    return give(out, String::new(), items);
}

/// Format `text` at column width 120 and return the formatted text in `*out` (`superc_format`).
@export("superc_format")
pub fn format_text(text: *const u8, text_len: usize, out: *mut *mut Res) i32 {
    if out == null {
        return status(Code::InvalidArgument);
    }
    return switch syn::format_file("<text>", view(text, text_len), 120) {
        Ok(t) => give(out, t, Vector::<ResItem>::new()),
        Err(e) => status(e.code),
    };
}

/// Return the number of items stored in `r`, or `0` if `r` is null (`superc_result_count`).
@export("superc_result_count")
pub const fn result_count(r: *const Res) usize {
    if r == null {
        return 0;
    }
    return unsafe (*r).items.len();
}

/// Write pointer and byte length of `r`'s text buffer; valid until `superc_result_free` (`superc_result_text`).
@export("superc_result_text")
pub const fn result_text(r: *const Res, ptr: *mut *const u8, len: *mut usize) {
    if r == null || ptr == null || len == null {
        return;
    }
    unsafe *ptr = unsafe (*r).text.as_ptr();
    unsafe *len = unsafe (*r).text.len();
}

/// Populate `*item` (caller sets `item.size >= sizeof(CItem)`) with item `i` of `r` (`superc_result_item`).
/// Ownership: string pointers in `*item` borrow `r` until `superc_result_free`.
@export("superc_result_item")
pub const fn result_item(r: *const Res, i: usize, item: *mut CItem) i32 {
    if r == null || item == null || i >= unsafe (*r).items.len() || (unsafe (*item).size) as usize < sizeof(CItem) {
        return status(Code::InvalidArgument);
    }
    let it = unsafe &(*r).items[i];
    unsafe *item = CItem {
        size: sizeof(CItem) as u32,
        api_version: API_VERSION,
        file: it.file.as_ptr(),
        file_len: it.file.len(),
        start: it.start,
        end: it.end,
        severity: it.severity,
        code: it.code,
        text: it.text.as_ptr(),
        text_len: it.text.len(),
    };
    return 0;
}

/// Free a result handle returned by `superc_*`; null is a no-op (`superc_result_free`).
@export("superc_result_free")
pub fn result_free(r: *mut Res) {
    c_handle(r);
    if r != null {
        let _ = from_heap(r);
    }
}

/// Return static pointer and length for the stable diagnostic name of `code`, or empty if unknown (`superc_code_name`).
@export("superc_code_name")
pub const fn code_name(code: u32, ptr: *mut *const u8, len: *mut usize) {
    if ptr == null || len == null {
        return;
    }
    let n = if code <= 0xFFFF {
        dc::name(code as u16)
    } else {
        ""
    };
    unsafe *ptr = n.ptr();
    unsafe *len = n.len();
}

/// Version 1 C-ABI function dispatch table filled by `superc_api_table`.
pub struct TableV1 {
    /// Byte size of the populated table (`sizeof(TableV1)`).
    pub size: u32,
    /// Dispatch table ABI version (`TABLE_V1`).
    pub version: u32,
    /// Function pointer for `superc_api_version`.
    pub api_version: fn() u32,
    /// Function pointer for `superc_session_open_file`.
    pub session_open_file: fn(*const u8, usize, *const u8, usize, *mut *mut Handle) i32,
    /// Function pointer for `superc_session_open_project`.
    pub session_open_project: fn(*const u8, usize, *const u8, usize, *mut *mut Handle) i32,
    /// Function pointer for `superc_session_free`.
    pub session_free: fn(*mut Handle),
    /// Function pointer for `superc_session_generation`.
    pub session_generation: fn(*const Handle) u64,
    /// Function pointer for `superc_session_set_text`.
    pub session_set_text: fn(*mut Handle, *const u8, usize, *const u8, usize, *mut i64) i32,
    /// Function pointer for `superc_session_check`.
    pub session_check: fn(*mut Handle) i32,
    /// Function pointer for `superc_session_error`.
    pub session_error: fn(*mut Handle, *mut *mut Res) i32,
    /// Function pointer for `superc_session_diagnostics`.
    pub session_diagnostics: fn(*mut Handle, u64, *mut *mut Res) i32,
    /// Function pointer for `superc_session_symbol_at`.
    pub session_symbol_at: fn(*mut Handle, u64, *const u8, usize, u32, *mut *mut Res) i32,
    /// Function pointer for `superc_session_references`.
    pub session_references: fn(*mut Handle, u64, *const u8, usize, u32, *mut *mut Res) i32,
    /// Function pointer for `superc_format`.
    pub format: fn(*const u8, usize, *mut *mut Res) i32,
    /// Function pointer for `superc_result_count`.
    pub result_count: fn(*const Res) usize,
    /// Function pointer for `superc_result_text`.
    pub result_text: fn(*const Res, *mut *const u8, *mut usize),
    /// Function pointer for `superc_result_item`.
    pub result_item: fn(*const Res, usize, *mut CItem) i32,
    /// Function pointer for `superc_result_free`.
    pub result_free: fn(*mut Res),
    /// Function pointer for `superc_code_name`.
    pub code_name: fn(u32, *mut *const u8, *mut usize),
}

/// Fill `*table` with the version 1 C-ABI function pointers (`superc_api_table`).
@export("superc_api_table")
pub const fn api_table(version: u32, table: *mut TableV1, size: usize) i32 {
    if version != TABLE_V1 {
        return status(Code::VersionMismatch);
    }
    if table == null || size < sizeof(TableV1) {
        return status(Code::InvalidArgument);
    }
    unsafe *table = TableV1 {
        size: sizeof(TableV1) as u32,
        version: TABLE_V1,
        api_version: api_version,
        session_open_file: session_open_file,
        session_open_project: session_open_project,
        session_free: session_free,
        session_generation: session_generation,
        session_set_text: session_set_text,
        session_check: session_check,
        session_error: session_error,
        session_diagnostics: session_diagnostics,
        session_symbol_at: session_symbol_at,
        session_references: session_references,
        format: format_text,
        result_count: result_count,
        result_text: result_text,
        result_item: result_item,
        result_free: result_free,
        code_name: code_name,
    };
    return 0;
}
