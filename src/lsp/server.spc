// Synchronous single-threaded Language Server Protocol server (`super-c lsp`) over stdio.
// Updates built roots incrementally via `analysis::recompile`, falling back to full codegen-free
// compiles on structural changes (`SC_LSP_NO_INCR=1` forces full compiles; `SC_LSP_BUDGET_MB` caps
// resident packages). Runs cancelable borrowck/proof rounds after edits; keeps all paths absolute.
import stdio;
import stdlib;
import std::platform::fs;
import std::platform::process;
import ast::parser as par;
import lexer::lexer as lex;
import module::loader as loader;
import build_system::manifest as bman;
import lsp::json as json;
import lsp::transport as transport;
import lsp::text as text;
import lsp::analysis as analysis;
import lsp::features as feat;
import driver::util as dutil;
import lsp::buildtoml as btoml;
import lsp::lir as llir;
import ast::ast as astn;
import utils::diag_codes as dc;

/// Open editor overlay document tracked by URI, canonical filesystem path, buffer text, and LSP version.
pub(package) struct Doc {
    pub(package) uri: String,
    pub(package) path: String,
    pub(package) txt: String,
    pub(package) version: i64,
}

/// Precomputed workspace symbol entry caching UTF-16 line/column ranges so symbol queries avoid re-scanning sources.
pub(package) struct CachedSym {
    pub(package) name: String,
    pub(package) kind: i32,
    pub(package) module: u32,
    pub(package) start: u32,
    pub(package) sl: u32,
    pub(package) sc: u32,
    pub(package) el: u32,
    pub(package) ec: u32,
}

/// Independent analysis snapshot for one project root or swept standalone file chunk.
/// Retains its own incremental `loader::Package`, cached diagnostics, symbol index, and LRU `last_used` tick.
pub(package) struct Root {
    pub(package) ws: String,
    pub(package) root_file: String,
    pub(package) root_dir: String,
    pub(package) alt_dir: String,
    pub(package) origin: String,
    pub(package) sweep: bool,
    pub(package) chunk: u32,
    pub(package) members: Vector<String>,
    pub(package) pkg: loader::Package,
    pub(package) files: Vector<String>,
    pub(package) file_order: Vector<u32>,
    pub(package) diags: Vector<analysis::DiagRec>,
    pub(package) pos: Vector<u32>,
    pub(package) ws_syms: Vector<CachedSym>,
    pub(package) exports: Vector<feat::ExportSym>,
    pub(package) built: bool,
    pub(package) compacted: bool,
    pub(package) last_used: u64,
}

const PROBE_VARIANTS: i32 = 3;

/// Top-level LSP server state owning open overlays, lazy/compacted `Root` snapshots, client capabilities,
/// and the queued JSON-RPC message buffer drained during cooperative background borrow checking.
pub(package) struct Server {
    pub(package) docs: Vector<Doc>,
    pub(package) roots: Vector<Root>,
    pub(package) has_manifest: bool,
    pub(package) std_dir: String,
    pub(package) target: i32,
    pub(package) published: Vector<String>,
    pub(package) ws_root: String,
    pub(package) folders: Vector<String>,
    pub(package) out_folders: Vector<String>,
    pub(package) out_skips: Vector<String>,
    pub(package) swept: Vector<SweptDir>,
    pub(package) canceled_tick: Vector<u64>,
    pub(package) last_req_tick: u64,
    pub(package) shutdown_seen: bool,
    pub(package) initialized: bool,
    pub(package) revision: u64,
    pub(package) canceled: Vector<String>,
    pub(package) queue: Vector<String>,
    pub(package) queue_kind: Vector<u8>,
    pub(package) input_end: bool,
    pub(package) bc_unpublished: bool,
    pub(package) cap_hier_symbols: bool,
    pub(package) cap_doc_changes: bool,
    pub(package) cap_pull_diags: bool,
    pub(package) cap_delta_tokens: bool,
    pub(package) cap_action_literals: bool,
    pub(package) cap_action_resolve: bool,
    pub(package) cap_watch_dynreg: bool,
    pub(package) parent_pid: i64,
    pub(package) max_results: usize,
    pub(package) budget_mb: i64,
    pub(package) tick: u64,
    pub(package) tok_uris: Vector<String>,
    pub(package) tok_ids: Vector<u64>,
    pub(package) tok_data: Vector<Vector<u32>>,
    pub(package) tok_next: u64,
}

/// Standalone `.spc` file discovered during workspace folder sweeping outside any `build.toml` root.
pub(package) struct SweptFile {
    pub(package) path: String,
    pub(package) canon: String,
    pub(package) root_dir: String,
    pub(package) alt_dir: String,
}

/// Cached directory sweep result grouping standalone `SweptFile`s under one workspace `folder`.
pub(package) struct SweptDir {
    pub(package) folder: String,
    pub(package) files: Vector<SweptFile>,
}

const SWEEP_MAX_DEPTH: u32 = 64;

const BATCH_CHUNK_MAX: usize = 100;
const SYNC_SWEEP_MAX: usize = 32;

const QUEUE_MAX: usize = 256;
const FOLD_MAX: usize = 65536;

const Q_OTHER: u8 = 0;
const Q_EDIT: u8 = 1;
const Q_REQUEST: u8 = 2;

fn msg_kind(msg: str) u8 {
    return switch json::parse(msg) {
        Ok(v) => if v.value_str("jsonrpc") != "2.0" || !v.contains_key("method") {
            Q_OTHER
        } else if v.contains_key("id") {
            Q_REQUEST
        } else {
            let m = v.value_str("method");
            if m == "textDocument/didChange" {
                Q_EDIT
            } else if m == "textDocument/didOpen" || m == "textDocument/didClose" {
                Q_REQUEST
            } else {
                Q_OTHER
            }
        },
        Err(_) => Q_OTHER,
    };
}

fn batch_poll_stop(ctx: *mut void) bool {
    return bc_stop(ctx, true);
}

const fn never_bc_stop(_ctx: *mut void, _between: bool) bool {
    return false;
}

// Cooperative cancellation context polled by `borrowck_pending` to buffer incoming messages without dropping stdin.
struct BcStop {
    pub(package) rd: *mut transport::Reader,
    pub(package) queue: *mut Vector<String>,
    pub(package) kind: *mut Vector<u8>,
    pub(package) end: *mut bool,
}

fn bc_stop(ctx: *mut void, between: bool) bool {
    let s = unsafe &mut *(ctx as *mut BcStop);
    let q = unsafe &mut *s.queue;
    let kd = unsafe &mut *s.kind;
    let end = unsafe &mut *s.end;
    while q.len() < QUEUE_MAX && !*end && unsafe (*s.rd).pending() {
        let mo = transport::read_message(unsafe &mut *s.rd);
        if mo.is_none() {
            *end = true;
            break;
        }
        let msg = mo.unwrap();
        kd.push(msg_kind(&msg));
        q.push(msg);
    }
    for k in 0..kd.len() {
        if kd[k] == Q_EDIT || between && kd[k] == Q_REQUEST {
            return true;
        }
    }
    return false;
}

fn respond(f: *mut stdio::FILE, id: &json::JSON, result: &json::JSON) {
    let mut body = String::with_capacity(256);
    body.push_str("{\"jsonrpc\":\"2.0\",\"id\":");
    id.dump_into(&mut body);
    body.push_str(",\"result\":");
    result.dump_into(&mut body);
    body.push_byte(b'}');
    transport::write_message(f, &body);
}

fn respond_raw(f: *mut stdio::FILE, id: &json::JSON, result: str) {
    let mut body = String::with_capacity(result.len() + 40);
    body.push_str("{\"jsonrpc\":\"2.0\",\"id\":");
    id.dump_into(&mut body);
    body.push_str(",\"result\":");
    body.push_str(result);
    body.push_byte(b'}');
    transport::write_message(f, &body);
}

fn diag_json(range: json::JSON, severity: i64, code: u16, source: str, msg: str) json::JSON {
    let mut dj = json::JSON::object();
    dj.emplace("range", range);
    dj.emplace("severity", json::JSON::integer(severity));
    if code != dc::NONE {
        dj.emplace("code", json::JSON::str(dc::name(code)));
    }
    dj.emplace("source", json::JSON::str(source));
    dj.emplace("message", json::JSON::str(msg));
    if severity == 4 {
        let mut tags = json::JSON::array();
        tags.push_back(json::JSON::integer(1));
        dj.emplace("tags", tags);
    }
    return dj;
}

fn respond_null(f: *mut stdio::FILE, req: &json::JSON) {
    respond_raw(f, req.at_key("id"), "null");
}

fn send_error(f: *mut stdio::FILE, id: &json::JSON, code: i64, msg: str) {
    let mut body = String::with_capacity(128);
    body.push_str("{\"jsonrpc\":\"2.0\",\"id\":");
    id.dump_into(&mut body);
    body.push_str(",\"error\":{\"code\":");
    body.push_i64(code);
    body.push_str(",\"message\":");
    json::dump_escaped(msg, &mut body);
    body.push_str("}}");
    transport::write_message(f, &body);
}

fn register_watchers(f: *mut stdio::FILE) {
    transport::write_message(
        f,
        M"({"jsonrpc":"2.0","id":"sc-reg-watch","method":"client/registerCapability","params":{"registrations":[{"id":"sc-watch","method":"workspace/didChangeWatchedFiles","registerOptions":{"watchers":[{"globPattern":"**/*.spc"},{"globPattern":"**/build.toml"},{"globPattern":"**/*.lir"}]}}]}})",
    );
}

fn notify(f: *mut stdio::FILE, method: str, params: &json::JSON) {
    let mut body = String::with_capacity(256);
    body.push_str("{\"jsonrpc\":\"2.0\",\"method\":");
    json::dump_escaped(method, &mut body);
    body.push_str(",\"params\":");
    params.dump_into(&mut body);
    body.push_byte(b'}');
    transport::write_message(f, &body);
}

fn range_json(src: str, ls: &Vector<u32>, start: u32, len: u32) json::JSON {
    let s = text::offset_to_pos(src, ls, start);
    let e = text::offset_to_pos(src, ls, start + len);
    return range_json_pos(s.line, s.character, e.line, e.character);
}

fn range_json_pos(sl: u32, sc: u32, el: u32, ec: u32) json::JSON {
    let mut sp = json::JSON::object();
    sp.emplace("line", json::JSON::integer(sl));
    sp.emplace("character", json::JSON::integer(sc));
    let mut ep = json::JSON::object();
    ep.emplace("line", json::JSON::integer(el));
    ep.emplace("character", json::JSON::integer(ec));
    let mut r = json::JSON::object();
    r.emplace("start", sp);
    r.emplace("end", ep);
    return r;
}

// Memoized line-start offset table for `(root r, module m)` reused across batch position conversions.
struct LsMemo {
    pub(package) r: usize,
    pub(package) m: u32,
    pub(package) ls: Vector<u32>,
}

extend LsMemo {
    fn new() LsMemo {
        return LsMemo { r: lex::USIZE_MAX, m: 0xFFFFFFFF, ls: Vector::<u32>::new() };
    }

    fn update(self: &mut Self, r: usize, m: u32, src: str) {
        if self.r != r || self.m != m {
            self.ls = text::line_starts(src);
            self.r = r;
            self.m = m;
        }
    }
}

// Deduplicated batch of `(uri, diagnostic_array)` payloads prepared for `textDocument/publishDiagnostics`.
struct PubSet {
    pub(package) uris: Vector<String>,
    pub(package) arrs: Vector<json::JSON>,
}

extend PubSet {
    fn push_all(self: &mut Self, uri: String, arr: json::JSON) {
        let i = self.slot(uri);
        self.arrs.set(i, arr);
    }

    fn slot(self: &mut Self, uri: String) usize {
        for i in 0..self.uris.len() {
            if self.uris.at(i).as_str() == uri.as_str() {
                return i;
            }
        }
        self.uris.push(uri);
        self.arrs.push(json::JSON::array());
        return self.uris.len() - 1;
    }
}

/// Build the advertised LSP capabilities JSON, enabling pull diagnostics, token deltas, and lazy
/// code-action resolve only when the client advertised support during `initialize`.
pub(package) fn capabilities_with(pull: bool, delta: bool, resolve: bool) String {
    let mut s = String::from_str(
        "{\"capabilities\":{\"positionEncoding\":\"utf-16\",\"textDocumentSync\":{\"openClose\":true,\"change\":2},\"hoverProvider\":true,\"definitionProvider\":true,\"typeDefinitionProvider\":true,\"implementationProvider\":true,\"referencesProvider\":true,\"documentHighlightProvider\":true,\"renameProvider\":{\"prepareProvider\":true},\"documentFormattingProvider\":true,\"callHierarchyProvider\":true,\"typeHierarchyProvider\":true,\"completionProvider\":{\"triggerCharacters\":[\".\",\":\",\"@\",\"'\",\"[\"]},\"signatureHelpProvider\":{\"triggerCharacters\":[\"(\",\",\",\"<\"]},\"documentSymbolProvider\":true,\"workspaceSymbolProvider\":true,\"foldingRangeProvider\":true,\"selectionRangeProvider\":true,\"inlayHintProvider\":true",
    );
    s.push_str(",\"codeActionProvider\":{\"codeActionKinds\":[\"quickfix\",\"source.fixAll\"]");
    if resolve {
        s.push_str(",\"resolveProvider\":true");
    }
    s.push_str("}");
    if pull {
        s.push_str(",\"diagnosticProvider\":{\"interFileDependencies\":true,\"workspaceDiagnostics\":false}");
    }
    s.push_str(
        ",\"semanticTokensProvider\":{\"legend\":{\"tokenTypes\":[\"namespace\",\"type\",\"enum\",\"enumMember\",\"interface\",\"typeParameter\",\"parameter\",\"variable\",\"property\",\"function\",\"method\",\"keyword\"],\"tokenModifiers\":[\"declaration\",\"readonly\"]},\"range\":true,\"full\":",
    );
    if delta {
        s.push_str("{\"delta\":true}");
    } else {
        s.push_str("true");
    }
    s.push_str(
        "},\"workspace\":{\"workspaceFolders\":{\"supported\":true,\"changeNotifications\":true}}},\"serverInfo\":{\"name\":\"super-c lsp\",\"version\":\"0.3\"}}",
    );
    return s;
}

fn uri_doc_path(uri: str) String {
    let raw = text::uri_to_path(uri);
    return analysis::canon_path(&raw);
}

const fn doc_uri(req: &json::JSON) str {
    if let Some(params) = req.value("params") {
        if let Some(td) = params.value("textDocument") {
            return td.value_str("uri");
        }
    }
    return "";
}

const fn is_manifest_path(path: str) bool {
    return path.ends_with("build.toml");
}

const fn is_lir_path(path: str) bool {
    return path.ends_with(".lir");
}

// Resolved cursor or selection target locating root `r`, module `m`, and byte range `[off, end)`.
struct Hit {
    pub(package) ok: bool,
    pub(package) r: usize,
    pub(package) m: usize,
    pub(package) off: u32,
    pub(package) end: u32,
}

// Reference hit paired with its canonical filesystem `path` for deterministic cross-root sorting and deduplication.
struct KeyedHit {
    pub(package) path: String,
    pub(package) h: RefHit,
}

const fn keyed_hit_cmp(x: &KeyedHit, y: &KeyedHit) i32 {
    let c = x.path.cmp(&y.path);
    if c != 0 {
        return c;
    }
    if x.h.s != y.h.s {
        return x.h.s.cmp(&y.h.s);
    }
    return x.h.e.cmp(&y.h.e);
}

// Workspace-symbol match keyed by file path and cached UTF-16 range for deduplicated cross-root ranking.
struct KeyedSym {
    pub(package) path: String,
    pub(package) r: u32,
    pub(package) sym: feat::WsSym,
    pub(package) cached: bool,
    pub(package) sl: u32,
    pub(package) sc: u32,
    pub(package) el: u32,
    pub(package) ec: u32,
}

const fn keyed_sym_cmp(x: &KeyedSym, y: &KeyedSym) i32 {
    let c = x.path.cmp(&y.path);
    if c != 0 {
        return c;
    }
    return x.sym.start.cmp(&y.sym.start);
}

// Single reference span `[s, e)` inside root `r`, module `m`.
struct RefHit {
    pub(package) r: u32,
    pub(package) m: u32,
    pub(package) s: u32,
    pub(package) e: u32,
}

const fn valid_id(id: &json::JSON) bool {
    return id.is_string() || id.is_number();
}

/// Run the blocking stdio LSP server loop.
/// Returns 0 after a clean `shutdown` followed by `exit`, or 1 on EOF or `exit` before `shutdown`.
pub(package) fn run(std_dir: str, target: i32) i32 {
    let mut log = String::new();
    loader::set_load_log(&mut log);
    let code = serve(std_dir, target, &mut log);
    loader::set_load_log(null);
    return code;
}

/// Initialize a persistent in-memory step-driven LSP session for WebAssembly hosts (`--step`).
/// Returns 0 on success on WebAssembly, or 1 on non-WebAssembly targets.
@platform(wasm)
pub(package) fn init_step_session(std_dir: str, target: i32) i32 {
    let raw = (unsafe stdlib::malloc(sizeof(WasmLspSession))) as *mut WasmLspSession;
    if raw == null {
        return 1;
    }
    unsafe raw[0] = WasmLspSession {
        sv: Server { std_dir: String::from_str(std_dir), target: target, max_results: 5000 },
        rd: transport::Reader::new(stdio::stdin()),
        log: String::new(),
    };
    unsafe {
        WASM_LSP = raw;
        loader::set_load_log(&mut (*raw).log);
    }
    return 0;
}

@platform(!wasm)
pub(package) const fn init_step_session(_std_dir: str, _target: i32) i32 {
    return 1;
}

@platform(wasm)
struct WasmLspSession {
    sv: Server,
    rd: transport::Reader,
    log: String,
}

@platform(wasm)
static mut WASM_LSP: *mut WasmLspSession = null;

/// Allocate `len` bytes in Wasm linear memory for passing a JSON-RPC payload to [`sc_lsp_step`].
@platform(wasm)
@export("sc_lsp_alloc")
pub fn sc_lsp_alloc(len: usize) *mut u8 {
    if len == 0 {
        return null;
    }
    return (unsafe stdlib::malloc(len)) as *mut u8;
}

/// Release a buffer previously allocated by [`sc_lsp_alloc`].
@platform(wasm)
@export("sc_lsp_free")
pub fn sc_lsp_free(ptr: *mut u8) {
    if ptr != null {
        unsafe stdlib::free(ptr);
    }
}

/// Dispatch one UTF-8 JSON-RPC message on the active Wasm LSP session and write framed replies to `stdout`.
/// Returns -1 while the session remains open, 0 after clean `shutdown` + `exit`, or 1 on error.
@platform(wasm)
@export("sc_lsp_step")
pub fn sc_lsp_step(ptr: *const u8, len: usize) i32 {
    let raw = unsafe WASM_LSP;
    if raw == null {
        return 1;
    }
    let msg = if ptr != null && len != 0 {
        unsafe str::from_raw(ptr, len)
    } else {
        ""
    };
    let fout = stdio::stdout();
    let rc = unsafe handle_one_message(&mut (*raw).sv, fout, &mut (*raw).rd, msg, &mut (*raw).log);
    if rc >= 0 {
        return rc;
    }
    while unsafe (*raw).sv.queue.len() != 0 {
        let _ = unsafe (*raw).sv.queue_kind.remove(0);
        let qm = unsafe (*raw).sv.queue.remove(0);
        if qm.is_none() {
            break;
        }
        let s = qm.unwrap();
        let qrc = unsafe handle_one_message(&mut (*raw).sv, fout, &mut (*raw).rd, &s, &mut (*raw).log);
        if qrc >= 0 {
            return qrc;
        }
    }
    return -1;
}

// Main LSP stdio event loop: drain queued or stdin JSON-RPC frames, honor `$/cancelRequest` and
// `shutdown`/`exit` protocol lifecycle, dispatch requests/notifications, and advance background
// borrowck when idle. Returns 0 after clean `shutdown` + `exit`, or 1 on premature `exit`.
fn serve(std_dir: str, target: i32, log: &mut String) i32 {
    let mut sv = Server { std_dir: String::from_str(std_dir), target: target, max_results: 5000 };
    let fin = stdio::stdin();
    let fout = stdio::stdout();
    let mut rd = transport::Reader::new(fin);
    loop {
        let msgo = if sv.queue.len() != 0 {
            let _ = sv.queue_kind.remove(0);
            sv.queue.remove(0)
        } else if sv.input_end {
            Option::<String>::None
        } else {
            transport::read_message(&mut rd)
        };
        if msgo.is_none() {
            return 1;
        }
        let msg = msgo.unwrap();
        let rc = handle_one_message(&mut sv, fout, &mut rd, &msg, log);
        if rc >= 0 {
            return rc;
        }
    }
}

// Parse and dispatch a single JSON-RPC message on `sv`. Returns -1 to keep serving, 0 after
// clean `shutdown` + `exit`, or 1 on premature `exit` or lost parent process.
fn handle_one_message(sv: &mut Server, fout: *mut stdio::FILE, rd: &mut transport::Reader, msg: str, log: &mut String) i32 {
    log.truncate(0);
    let mut req = json::JSON::default();
    let mut bad = true;
    switch json::parse(msg) {
        Ok(v) => {
            req = v;
            bad = false;
        },
        Err(e) => {
            let nullid = json::JSON::default();
            let em = e;
            send_error(fout, &nullid, -32700, &em);
        },
    }
    if bad {
        return -1;
    }
    let is_req = req.contains_key("id");
    if is_req && !valid_id(req.at_key("id")) {
        let nullid = json::JSON::default();
        send_error(fout, &nullid, -32600, "invalid request id");
        return -1;
    }
    let jr_ok = req.value_str("jsonrpc") == "2.0";
    let mo = req.value("method");
    let m_ok = mo.is_some() && mo.unwrap().is_string();
    if jr_ok && !m_ok && is_req && (req.contains_key("result") || req.contains_key("error")) {
        return -1;
    }
    if !jr_ok || !m_ok {
        if is_req {
            send_error(fout, req.at_key("id"), -32600, "invalid request");
        }
        return -1;
    }
    sv.tick += 1;
    if sv.parent_pid > 0 && !process::is_alive(sv.parent_pid as u32).unwrap_or(true) {
        return 1;
    }
    let method = req.value_str("method");
    if method == "exit" {
        if sv.shutdown_seen {
            return 0;
        }
        return 1;
    }
    if !sv.initialized && method != "initialize" {
        if is_req {
            send_error(fout, req.at_key("id"), -32002, "server not initialized");
        }
        return -1;
    }
    if sv.shutdown_seen && method != "shutdown" {
        if is_req {
            send_error(fout, req.at_key("id"), -32600, "server is shutting down");
        }
        return -1;
    }
    if method == "$/cancelRequest" {
        if let Some(params) = req.value("params") {
            if let Some(cid) = params.value("id") {
                sv.canceled.push(cid.dump());
                sv.canceled_tick.push(sv.tick);
                if sv.canceled.len() > 64 {
                    let _ = sv.canceled.remove(0);
                    let _ = sv.canceled_tick.remove(0);
                }
            }
        }
        return -1;
    }
    if is_req {
        let ids = req.at_key("id").dump();
        let mut hit = false;
        let mut k: usize = 0;
        while k < sv.canceled.len() {
            if *sv.canceled_tick.at(k) <= sv.last_req_tick {
                let _ = sv.canceled.remove(k);
                let _ = sv.canceled_tick.remove(k);
            } else if sv.canceled.at(k).as_str() == ids.as_str() {
                hit = true;
                let _ = sv.canceled.remove(k);
                let _ = sv.canceled_tick.remove(k);
            } else {
                k += 1;
            }
        }
        sv.last_req_tick = sv.tick;
        if hit {
            send_error(fout, req.at_key("id"), -32800, "request canceled");
            return -1;
        }
    }
    switch method {
        "initialize" => {
            if sv.initialized {
                send_error(fout, req.at_key("id"), -32600, "initialize was already accepted");
            } else {
                sv.on_initialize(&req, fout);
            }
        },
        "initialized" => {
            if sv.cap_watch_dynreg {
                register_watchers(fout);
            }
            sv.rebuild_all(fout, false, true);
        },
        "shutdown" => {
            sv.shutdown_seen = true;
            respond_null(fout, &req);
        },
        "textDocument/didOpen" => {
            sv.revision += 1;
            sv.on_did_open(&req, fout);
        },
        "textDocument/didChange" => {
            sv.revision += 1;
            sv.on_did_change(&req, fout, rd);
        },
        "textDocument/didSave" => {},
        "textDocument/didClose" => {
            sv.revision += 1;
            sv.on_did_close(&req, fout);
        },
        "workspace/didChangeWatchedFiles" => {
            sv.revision += 1;
            sv.on_watched_files(&req, fout);
        },
        "workspace/didChangeWorkspaceFolders" => {
            sv.revision += 1;
            sv.on_folders_changed(&req, fout);
        },
        "workspace/didChangeConfiguration" => {
            sv.revision += 1;
            sv.rebuild_all(fout, false, true);
        },
        _ => {
            if is_req {
                switch method {
                    "textDocument/hover" => sv.on_hover(&req, fout),
                    "textDocument/definition" => sv.on_definition(&req, fout, false),
                    "textDocument/typeDefinition" => sv.on_definition(&req, fout, true),
                    "textDocument/implementation" => sv.on_implementation(&req, fout),
                    "textDocument/references" => sv.on_references(&req, fout),
                    "textDocument/documentHighlight" => sv.on_document_highlight(&req, fout),
                    "textDocument/prepareRename" => sv.on_prepare_rename(&req, fout),
                    "textDocument/rename" => sv.on_rename(&req, fout),
                    "textDocument/formatting" => sv.on_formatting(&req, fout),
                    "textDocument/semanticTokens/full" => sv.on_semantic_tokens(&req, fout, false),
                    "textDocument/semanticTokens/range" => sv.on_semantic_tokens(&req, fout, true),
                    "textDocument/semanticTokens/full/delta" => sv.on_semantic_tokens_delta(&req, fout),
                    "textDocument/diagnostic" => sv.on_pull_diagnostic(&req, fout),
                    "textDocument/prepareCallHierarchy" => sv.on_prepare_call_hierarchy(&req, fout),
                    "callHierarchy/incomingCalls" => sv.on_incoming_calls(&req, fout),
                    "callHierarchy/outgoingCalls" => sv.on_outgoing_calls(&req, fout),
                    "textDocument/prepareTypeHierarchy" => sv.on_prepare_type_hierarchy(&req, fout),
                    "typeHierarchy/supertypes" => sv.on_type_hierarchy_related(&req, fout, true),
                    "typeHierarchy/subtypes" => sv.on_type_hierarchy_related(&req, fout, false),
                    "codeAction/resolve" => sv.on_code_action_resolve(&req, fout),
                    "textDocument/completion" => sv.on_completion(&req, fout),
                    "textDocument/signatureHelp" => sv.on_signature_help(&req, fout),
                    "textDocument/documentSymbol" => sv.on_document_symbol(&req, fout),
                    "workspace/symbol" => sv.on_workspace_symbol(&req, fout),
                    "textDocument/foldingRange" => sv.on_folding_range(&req, fout),
                    "textDocument/selectionRange" => sv.on_selection_range(&req, fout),
                    "textDocument/inlayHint" => sv.on_inlay_hint(&req, fout),
                    "textDocument/codeAction" => sv.on_code_action(&req, fout),
                    _ => send_error(fout, req.at_key("id"), -32601, "method not found"),
                }
            }
        },
    }
    sv.clear_src_caches();
    if sv.initialized && !sv.shutdown_seen {
        sv.borrowck_round(fout, rd);
        sv.clear_src_caches();
    }
    return -1;
}

extend Server {
    fn clear_src_caches(self: &mut Self) {
        for r in 0..self.roots.len() {
            self.roots[r].pkg.clear_src_cache();
        }
    }

    const fn find_doc(self: &Self, uri: str) i32 {
        for i in 0..self.docs.len() {
            if self.docs.at(i).uri.as_str() == uri {
                return i as i32;
            }
        }
        return -1;
    }

    const fn root_module(self: &Self, r: usize, path: str) i32 {
        let files = &self.roots.at(r).files;
        let ord = &self.roots.at(r).file_order;
        if ord.len() == files.len() && ord.len() != 0 {
            let mut lo: usize = 0;
            let mut hi = ord.len();
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let m = (*ord.at(mid)) as usize;
                let c = files.at(m).as_str().cmp(&path);
                if c < 0 {
                    lo = mid + 1;
                } else if c > 0 {
                    hi = mid;
                } else {
                    return m as i32;
                }
            }
            return -1;
        }
        for m in 0..files.len() {
            if files.at(m).as_str() == path {
                return m as i32;
            }
        }
        return -1;
    }

    const fn is_batch(self: &Self, r: usize) bool {
        return self.roots.at(r).sweep;
    }

    const fn owning_root(self: &Self, path: str) i32 {
        for r in 0..self.roots.len() {
            if !self.is_batch(r) && self.roots.at(r).built && self.roots.at(r).pkg.modules.len() != 0 && self.root_module(
                r,
                path,
            ) >= 0 {
                return r as i32;
            }
        }
        for r in 0..self.roots.len() {
            if self.is_batch(r) && self.roots.at(r).built && self.roots.at(r).pkg.modules.len() != 0 && self.root_module(
                r,
                path,
            ) >= 0 {
                return r as i32;
            }
        }
        return -1;
    }

    const fn is_known_file(self: &Self, path: str) bool {
        for r in 0..self.roots.len() {
            if self.root_module(r, path) >= 0 {
                return true;
            }
        }
        for s in 0..self.swept.len() {
            let files = &self.swept.at(s).files;
            for k in 0..files.len() {
                let sf = files.at(k);
                if sf.canon.as_str() == path || sf.path.as_str() == path {
                    return true;
                }
            }
        }
        return false;
    }

    fn ensure_roots(self: &mut Self, rescan: bool) {
        for i in 0..self.docs.len() {
            let path = self.docs.at(i).path.as_str();
            if !path.ends_with(".spc") {
                continue;
            }
            let own = self.owning_root(path);
            if own >= 0 && !self.is_batch(own as usize) {
                continue;
            }
            let mut have = false;
            for r in 0..self.roots.len() {
                if self.roots.at(r).origin.as_str() == path {
                    have = true;
                }
            }
            if have {
                continue;
            }
            let mut rd = String::new();
            let mut ad = String::new();
            self.file_roots(path, &mut rd, &mut ad);
            self.roots.push(
                Root {
                    root_file: String::from_str(path),
                    root_dir: rd,
                    alt_dir: ad,
                    origin: String::from_str(path),
                    pkg: loader::Package::new(),
                },
            );
        }
        self.ensure_sweep_roots(rescan);
    }

    const fn folder_of(self: &Self, path: str) str {
        for i in 0..self.folders.len() {
            let fo = self.folders.at(i).as_str();
            if path.len() > fo.len() + 1 && path.starts_with(fo) && path[fo.len()] == b'/' {
                return fo;
            }
        }
        return "";
    }

    fn file_roots(self: &Self, path: str, rd: &mut String, ad: &mut String) {
        let dir = loader::dirname_of(path);
        *rd = String::from_str(dir);
        *ad = String::new();
        let fo = self.folder_of(path);
        if fo.len() == 0 {
            return;
        }
        let mut proj = String::from_str(dir);
        let mut sub = String::from_str(dir);
        for _ in 0..SWEEP_MAX_DEPTH + 1 {
            if proj.len() <= fo.len() || Server::has_manifest_file(&proj) {
                break;
            }
            sub = proj;
            proj = String::from_str(loader::dirname_of(&sub));
        }
        let src = Server::abs_under(&proj, "src");
        let alt = if dutil::is_dir(&src) {
            src.as_str()
        } else {
            ""
        };
        Server::roots_of(path, dir, &proj, alt, &sub, &self.std_dir, rd, ad);
    }

    fn roots_of(path: str, dir: str, proj: str, alt: str, sub: str, std_dir: str, rd: &mut String, ad: &mut String) {
        *rd = String::from_str(proj);
        *ad = String::from_str(alt);
        if alt.len() != 0 && !loader::imports_resolve(path, proj, alt, std_dir) {
            *rd = String::from_str(dir);
            *ad = String::new();
        } else if alt.len() == 0 && dir != proj {
            *rd = String::from_str(sub);
        }
    }

    fn has_manifest_file(dir: str) bool {
        let man = Server::abs_under(dir, "build.toml");
        return fs::stat(&man).map(|m: fs::Metadata| m.kind != fs::FileKind::Dir).unwrap_or(false);
    }

    fn ensure_sweep_roots(self: &mut Self, rescan: bool) {
        if rescan {
            self.swept.clear();
        }
        if !self.has_manifest && self.folders.len() == 0 {
            return;
        }
        for fi in 0..self.folders.len() {
            if fi == 0 && !self.has_manifest {
                continue;
            }
            let folder = self.folders.at(fi).clone();
            self.ensure_folder_sweep(&folder);
        }
    }

    fn swept_index(self: &mut Self, folder: str) usize {
        for i in 0..self.swept.len() {
            if self.swept.at(i).folder.as_str() == folder {
                return i;
            }
        }
        let osk = String::from_str(self.out_skip_of(folder));
        let mut files = Vector::<SweptFile>::new();
        Server::walk_project(folder, 0, &osk, &mut files);
        files.sort_by(|x: &SweptFile, y: &SweptFile| x.path.cmp(&y.path));
        self.swept.push(SweptDir { folder: String::from_str(folder), files: files });
        return self.swept.len() - 1;
    }

    fn ensure_folder_sweep(self: &mut Self, folder: str) {
        let si = self.swept_index(folder);
        let mut gfile = Vector::<usize>::new();
        let mut raw_cand = Vector::<Vector<String>>::new();
        let nfiles = self.swept.at(si).files.len();
        for k in 0..nfiles {
            let mut in_manifest = false;
            for r in 0..self.roots.len() {
                if !self.is_batch(r) && self.roots.at(r).origin.len() == 0 && self.root_module(
                    r,
                    &self.swept.at(si).files.at(k).canon,
                ) >= 0 {
                    in_manifest = true;
                    break;
                }
            }
            if in_manifest {
                continue;
            }
            if self.swept.at(si).files.at(k).root_dir.len() == 0 {
                let fp = self.swept.at(si).files.at(k).path.clone();
                let mut rd = String::new();
                let mut ad = String::new();
                self.file_roots(&fp, &mut rd, &mut ad);
                self.swept.index_mut(si).files.index_mut(k).root_dir = rd;
                self.swept.index_mut(si).files.index_mut(k).alt_dir = ad;
            }
            let sf = self.swept.at(si).files.at(k);
            let mut g = gfile.len();
            for j in 0..gfile.len() {
                let gf = self.swept.at(si).files.at(gfile[j]);
                if gf.root_dir.as_str() == sf.root_dir.as_str() && gf.alt_dir.as_str() == sf.alt_dir.as_str() {
                    g = j;
                }
            }
            if g == gfile.len() {
                gfile.push(k);
                raw_cand.push(Vector::<String>::new());
            }
            raw_cand.index_mut(g).push(sf.path.clone());
        }
        let mut c_gfile = Vector::<usize>::new();
        let mut c_idx = Vector::<u32>::new();
        let mut cand = Vector::<Vector<String>>::new();
        for g in 0..gfile.len() {
            let all = raw_cand.at(g);
            let mut off: usize = 0;
            let mut ci: u32 = 0;
            while off < all.len() {
                let end = (off + BATCH_CHUNK_MAX).min(all.len());
                let mut part = Vector::<String>::with_capacity(end - off);
                for i in off..end {
                    part.push(all.at(i).clone());
                }
                c_gfile.push(gfile[g]);
                c_idx.push(ci);
                cand.push(part);
                off = end;
                ci += 1;
            }
        }
        let mut found = Vector::<bool>::new();
        found.resize_default(c_gfile.len());
        for r in 0..self.roots.len() {
            if !self.is_batch(r) || self.roots.at(r).ws.as_str() != folder {
                continue;
            }
            let mut g = c_gfile.len();
            for j in 0..c_gfile.len() {
                let gf = self.swept.at(si).files.at(c_gfile[j]);
                if c_idx[j] == self.roots.at(r).chunk && gf.root_dir.as_str() == self.roots.at(r).root_dir.as_str() && gf.alt_dir.as_str() == self.roots.at(
                    r,
                ).alt_dir.as_str() {
                    g = j;
                }
            }
            let mut want = Vector::<String>::new();
            if g < c_gfile.len() {
                found.set(g, true);
                want = replace(cand.index_mut(g), Vector::<String>::new());
            }
            let mut same = self.roots.at(r).members.len() == want.len();
            if same {
                for i in 0..want.len() {
                    if self.roots.at(r).members.at(i).as_str() != want.at(i).as_str() {
                        same = false;
                    }
                }
            }
            if !same {
                self.roots[r].members = want;
                self.roots[r].built = false;
                self.roots[r].compacted = false;
            }
        }
        for g in 0..c_gfile.len() {
            if found[g] {
                continue;
            }
            let rd = self.swept.at(si).files.at(c_gfile[g]).root_dir.clone();
            let ad = self.swept.at(si).files.at(c_gfile[g]).alt_dir.clone();
            self.roots.push(
                Root {
                    ws: String::from_str(folder),
                    root_dir: rd,
                    alt_dir: ad,
                    sweep: true,
                    chunk: c_idx[g],
                    members: replace(cand.index_mut(g), Vector::<String>::new()),
                    pkg: loader::Package::new(),
                },
            );
        }
    }

    const fn out_skip_of(self: &Self, folder: str) str {
        for i in 0..self.out_folders.len() {
            if self.out_folders.at(i).as_str() == folder {
                return self.out_skips.at(i).as_str();
            }
        }
        return "";
    }

    fn set_out_skip(self: &mut Self, folder: str, out_dir: str) {
        let mut i: usize = 0;
        while i < self.out_folders.len() {
            if self.out_folders.at(i).as_str() == folder {
                let _ = self.out_folders.remove(i);
                let _ = self.out_skips.remove(i);
            } else {
                i += 1;
            }
        }
        self.out_folders.push(String::from_str(folder));
        self.out_skips.push(String::from_str(out_dir));
    }

    fn walk_project(proj: str, depth: u32, osk: str, out: &mut Vector<SweptFile>) {
        Server::walk_dir(proj, proj, depth, osk, out);
    }

    fn walk_dir(dir: str, proj: str, depth: u32, osk: str, out: &mut Vector<SweptFile>) {
        if depth > SWEEP_MAX_DEPTH {
            return;
        }
        let listed = dutil::list_dir(dir, false);
        if listed.is_none() {
            return;
        }
        let names = listed.unwrap();
        let top = dir == proj;
        for i in 0..names.len() {
            if top && osk.len() != 0 && names.at(i).as_str() == osk {
                continue;
            }
            let mut p = String::from_str(dir);
            p.push_byte(b'/');
            p.push_string(names.at(i));
            let lk = fs::lstat(&p);
            if lk.is_err() {
                continue;
            }
            let kind = lk.unwrap().kind;
            let real_dir = kind == fs::FileKind::Dir;
            if real_dir && Server::has_manifest_file(&p) {
                let mut nosk = String::from_str("build");
                let mp = Server::abs_under(&p, "build.toml");
                if let Some(m) = bman::load(&mp, false) {
                    nosk = m.out_dir.clone();
                }
                Server::walk_project(&p, depth + 1, &nosk, out);
            } else if real_dir {
                Server::walk_dir(&p, proj, depth + 1, "", out);
            } else if kind != fs::FileKind::DirSymlink && p.as_str().ends_with(".spc") && fs::stat(&p).map(
                |m: fs::Metadata| m.kind != fs::FileKind::Dir,
            ).unwrap_or(false) {
                let cp = analysis::canon_path(&p);
                out.push(SweptFile { path: p, canon: cp, root_dir: String::new(), alt_dir: String::new() });
            }
        }
    }

    const fn doc_open(self: &Self, path: str) bool {
        for i in 0..self.docs.len() {
            if self.docs.at(i).path.as_str() == path {
                return true;
            }
        }
        return false;
    }

    const fn drop_orphan_roots(self: &mut Self) {
        let mut r: usize = 0;
        while r < self.roots.len() {
            let mut keep = self.roots.at(r).origin.len() == 0 && !(self.roots.at(r).sweep && self.roots.at(r).members.len() == 0);
            if !keep {
                for i in 0..self.docs.len() {
                    if self.docs.at(i).path.as_str() == self.roots.at(r).origin.as_str() {
                        keep = true;
                    }
                }
            }
            if keep {
                r += 1;
            } else {
                let _ = self.roots.remove(r);
            }
        }
    }

    fn build_root(self: &mut Self, r: usize, ps: &mut PubSet, incr: bool) {
        let ef = Vector::<str>::new();
        let et = Vector::<str>::new();
        self.build_root_with_disk(r, ps, incr, &ef, &et);
    }

    fn build_root_with_disk(
        self: &mut Self,
        r: usize,
        ps: &mut PubSet,
        incr: bool,
        disk_files: &Vector<str>,
        disk_texts: &Vector<str>,
    ) {
        if incr && self.roots.at(r).built && self.roots.at(r).pkg.modules.len() != 0 && stdlib::getenv("SC_LSP_NO_INCR") == null {
            let mut ovf = Vector::<str>::new();
            let mut ovt = Vector::<str>::new();
            for i in 0..self.docs.len() {
                ovf.push(&self.docs.at(i).path);
                ovt.push(&self.docs.at(i).txt);
            }
            let rf9 = self.roots.at(r).root_file.clone();
            let ld9 = if self.roots.at(r).origin.len() == 0 && !self.roots.at(r).sweep {
                self.roots.at(r).ws.clone()
            } else {
                String::new()
            };
            let mut st = analysis::RecompileStats {};
            let mut old_diags = replace(&mut self.roots[r].diags, Vector::<analysis::DiagRec>::new());
            let ok = analysis::recompile_with_disk(
                &mut self.roots[r].pkg,
                self.target,
                &rf9,
                &ld9,
                &ovf,
                &ovt,
                disk_files,
                disk_texts,
                &mut old_diags,
                &mut st,
            );
            if ok {
                self.roots[r].diags = old_diags;
                self.publish_root_diags(r, ps, "");
                return;
            }
        }
        let mut ovf = Vector::<String>::new();
        let mut ovt = Vector::<String>::new();
        for i in 0..self.docs.len() {
            ovf.push(self.docs.at(i).path.clone());
            ovt.push(self.docs.at(i).txt.clone());
        }
        let mut diags = Vector::<analysis::DiagRec>::new();
        let rf = self.roots.at(r).root_file.clone();
        let rd = self.roots.at(r).root_dir.clone();
        let ad = self.roots.at(r).alt_dir.clone();
        self.roots[r].pkg = loader::Package::new();
        if self.is_batch(r) && self.roots.at(r).members.len() == 0 {
            self.roots[r].files = Vector::<String>::new();
            self.roots[r].file_order = Vector::<u32>::new();
            self.roots[r].diags = diags;
            self.roots[r].pos = Vector::<u32>::new();
            self.roots[r].ws_syms = Vector::<CachedSym>::new();
            self.roots[r].exports = Vector::<feat::ExportSym>::new();
            self.roots[r].built = true;
            return;
        }
        let ld = if self.roots.at(r).origin.len() == 0 && !self.roots.at(r).sweep {
            self.roots.at(r).ws.clone()
        } else {
            String::new()
        };
        let pkg = if self.is_batch(r) {
            analysis::compile_batch(
                &self.roots.at(r).members,
                &rd,
                &ad,
                &self.std_dir,
                self.target,
                ovf,
                ovt,
                &mut diags,
            )
        } else {
            analysis::compile(&rf, &rd, &ad, &self.std_dir, self.target, ovf, ovt, &ld, &mut diags)
        };
        self.install_built_pkg(r, pkg, diags);
        self.publish_root_diags(r, ps, "");
    }

    fn install_built_pkg(self: &mut Self, r: usize, pkg: loader::Package, diags: Vector<analysis::DiagRec>) {
        self.roots[r].pkg = pkg;
        let nmods = self.roots.at(r).pkg.modules.len();
        let mut files = Vector::<String>::with_capacity(nmods);
        let mut order = Vector::<u32>::with_capacity(nmods);
        for m in 0..nmods {
            let fp = analysis::canon_path(&self.roots.at(r).pkg.modules.at(m).file);
            files.push(fp);
            order.push(m as u32);
        }
        order.sort_by(
            fn(a: &u32, b: &u32) i32 {
                let c = files.at((*a) as usize).cmp(files.at((*b) as usize));
                if c != 0 {
                    return c;
                }
                return a.cmp(b);
            },
        );
        self.roots[r].files = files;
        self.roots[r].file_order = order;
        self.roots[r].built = true;
        self.roots[r].compacted = false;
        self.roots[r].last_used = self.tick;
        self.roots[r].diags = diags;
        self.roots[r].pos = Vector::<u32>::new();
        self.roots[r].ws_syms = Vector::<CachedSym>::new();
        self.roots[r].exports = Vector::<feat::ExportSym>::new();
    }

    fn publish_slot(self: &Self, r: usize, m: usize, owners: &Vector<usize>, ps: &mut PubSet, only: str) i64 {
        let file = self.roots.at(r).files.at(m).as_str();
        if only.len() != 0 && file != only {
            return -1;
        }
        for i in 0..owners.len() {
            if self.root_module(*owners.at(i), file) >= 0 {
                return -1;
            }
        }
        if self.is_batch(r) {
            for q in 0..self.roots.len() {
                if q != r && self.roots.at(q).origin.as_str() == file {
                    return -1;
                }
            }
        }
        return ps.slot(text::path_to_uri(file)) as i64;
    }

    fn publish_root_diags(self: &Self, r: usize, ps: &mut PubSet, only: str) {
        let root = self.roots.at(r);
        let evicted = root.pkg.modules.len() == 0;
        if evicted && root.pos.len() != root.diags.len() * 4 {
            return;
        }
        let mut only_m: i32 = -1;
        if only.len() != 0 {
            only_m = self.root_module(r, only);
            if only_m < 0 {
                return;
            }
        }
        let mut owners = Vector::<usize>::new();
        for q in 0..self.roots.len() {
            if q != r && self.roots.at(q).origin.len() == 0 && !self.roots.at(q).sweep && self.roots.at(q).built {
                owners.push(q);
            }
        }
        let mut slots = Vector::<i64>::new();
        let mut only_slot: i64 = -2;
        if only_m < 0 {
            slots.reserve(root.files.len());
            for _ in 0..root.files.len() {
                slots.push(-2);
            }
        } else {
            only_slot = self.publish_slot(r, only_m as usize, &owners, ps, only);
            if only_slot < 0 {
                return;
            }
        }
        let mut lm = LsMemo::new();
        for k in 0..root.diags.len() {
            let d = root.diags.at(k);
            let m = d.module as usize;
            if only_m >= 0 && m != only_m as usize {
                continue;
            }
            if m >= root.files.len() || !evicted && m >= root.pkg.modules.len() {
                continue;
            }
            let sl = if only_m >= 0 {
                only_slot
            } else {
                if slots[m] == -2 {
                    slots.set(m, self.publish_slot(r, m, &owners, ps, only));
                }
                slots[m]
            };
            if sl < 0 {
                continue;
            }
            let range = if evicted {
                range_json_pos(root.pos[4 * k], root.pos[4 * k + 1], root.pos[4 * k + 2], root.pos[4 * k + 3])
            } else {
                let src = root.pkg.source_of(m);
                lm.update(r, d.module, src);
                range_json(src, &lm.ls, d.start, d.len)
            };
            let mut dj = diag_json(range, d.severity, d.code, "super-c", &d.msg);
            if !evicted && d.rel_len > 0 {
                let src = root.pkg.source_of(m);
                let mut loc = json::JSON::object();
                loc.emplace("uri", json::JSON::str(ps.uris.at(sl as usize).as_str()));
                loc.emplace("range", range_json(src, &lm.ls, d.rel_start, d.rel_len));
                let mut ri = json::JSON::object();
                ri.emplace("location", loc);
                ri.emplace("message", json::JSON::str(&d.rel_msg));
                let mut rels = json::JSON::array();
                rels.push_back(ri);
                dj.emplace("relatedInformation", rels);
            }
            ps.arrs[sl as usize].push_back(dj);
        }
        if evicted {
            return;
        }
        for i in 0..self.docs.len() {
            let mi = self.root_module(r, &self.docs.at(i).path);
            if mi < 0 || only_m >= 0 && mi != only_m || root.pkg.modules.at(mi as usize).ast.get_ref().bc_dead.len() == 0 {
                continue;
            }
            let m = mi as usize;
            let sl = if only_m >= 0 {
                only_slot
            } else {
                if slots[m] == -2 {
                    slots.set(m, self.publish_slot(r, m, &owners, ps, only));
                }
                slots[m]
            };
            if sl < 0 {
                continue;
            }
            let src = root.pkg.source_of(m);
            lm.update(r, m as u32, src);
            let dead = &root.pkg.modules.at(m).ast.get_ref().bc_dead;
            for k in 0..dead.len() {
                let sp = dead[k];
                let range = range_json(src, &lm.ls, sp.start, sp.end - sp.start);
                ps.arrs[sl as usize].push_back(
                    diag_json(
                        range,
                        4,
                        dc::NONE,
                        "super-c",
                        "inactive code: the analysed target's build settings remove it",
                    ),
                );
            }
        }
    }

    fn diag_positions(self: &Self, r: usize) Vector<u32> {
        let root = self.roots.at(r);
        let mut pos = Vector::<u32>::new();
        pos.reserve(root.diags.len() * 4);
        let mut lm = LsMemo::new();
        for k in 0..root.diags.len() {
            let d = root.diags.at(k);
            if d.module as usize >= root.pkg.modules.len() {
                for _ in 0..4 {
                    pos.push(0);
                }
                continue;
            }
            let src = root.pkg.source_of(d.module as usize);
            lm.update(r, d.module, src);
            let sp = text::offset_to_pos(src, &lm.ls, d.start);
            let ep = text::offset_to_pos(src, &lm.ls, d.start + d.len);
            pos.push(sp.line);
            pos.push(sp.character);
            pos.push(ep.line);
            pos.push(ep.character);
        }
        return pos;
    }

    fn cached_ws_syms(self: &Self, r: usize) Vector<CachedSym> {
        let root = self.roots.at(r);
        let mut out = Vector::<CachedSym>::new();
        if root.pkg.modules.len() == 0 {
            return out;
        }
        let batch = self.is_batch(r);
        let mut searched = Vector::<bool>::new();
        searched.reserve(root.files.len());
        for m in 0..root.files.len() {
            let ok = if batch {
                m < root.pkg.lint_set.len() && root.pkg.lint_set[m] && self.in_workspace(root.files.at(m).as_str())
            } else {
                self.in_workspace(root.files.at(m).as_str())
            };
            searched.push(ok);
        }
        let mut hits = Vector::<feat::WsSym>::new();
        feat::workspace_symbols(&root.pkg, "", 0xFFFFFFFFusize, &searched, &mut hits);
        let mut lm = LsMemo::new();
        out.reserve(hits.len());
        for i in 0..hits.len() {
            let h = hits.at(i);
            let m = h.module as usize;
            if m >= root.pkg.modules.len() {
                continue;
            }
            let src = root.pkg.source_of(m);
            lm.update(r, h.module, src);
            let sp = text::offset_to_pos(src, &lm.ls, h.start);
            let ep = text::offset_to_pos(src, &lm.ls, h.end);
            out.push(
                CachedSym {
                    name: h.name.clone(),
                    kind: h.kind,
                    module: h.module,
                    start: h.start,
                    sl: sp.line,
                    sc: sp.character,
                    el: ep.line,
                    ec: ep.character,
                },
            );
        }
        return out;
    }

    fn evict_root(self: &mut Self, r: usize) {
        if self.roots.at(r).pkg.modules.len() == 0 {
            return;
        }
        let pos = self.diag_positions(r);
        let ws_syms = self.cached_ws_syms(r);
        let exports = feat::import_exports(&self.roots.at(r).pkg, self.is_batch(r));
        self.roots[r].pos = pos;
        self.roots[r].ws_syms = ws_syms;
        self.roots[r].exports = exports;
        self.roots[r].pkg = loader::Package::new();
        self.roots[r].compacted = true;
        Global::trim();
    }

    fn tag_version(self: &Self, params: &mut json::JSON, uri: str) {
        let path = text::uri_to_path(uri);
        for i in 0..self.docs.len() {
            if self.docs.at(i).uri.as_str() == uri || self.docs.at(i).path.as_str() == path.as_str() {
                params.emplace("version", json::JSON::integer(self.docs.at(i).version));
                return;
            }
        }
    }

    fn publish_manifest_diags(self: &Self, ps: &mut PubSet) {
        for d in 0..self.docs.len() {
            let doc = self.docs.at(d);
            if !is_manifest_path(&doc.path) {
                continue;
            }
            let src = doc.txt.as_str();
            let ls = text::line_starts(src);
            let diags = btoml::diagnostics(src);
            let mut any = json::JSON::array();
            for i in 0..diags.len() {
                let dg = diags.at(i);
                let dj = diag_json(range_json(src, &ls, dg.start, dg.len), 1, dg.code, "build.toml", &dg.msg);
                any.push_back(dj);
            }
            ps.push_all(doc.uri.clone(), any);
        }
    }

    fn publish_lir_diags(self: &Self, ps: &mut PubSet) {
        for d in 0..self.docs.len() {
            let doc = self.docs.at(d);
            if !is_lir_path(&doc.path) {
                continue;
            }
            let src = doc.txt.as_str();
            let ls = text::line_starts(src);
            let diags = llir::diagnostics(src);
            let mut any = json::JSON::array();
            for i in 0..diags.len() {
                let dg = diags.at(i);
                let mut dj = diag_json(range_json(src, &ls, dg.start, dg.len), 1, dc::NONE, "lir", &dg.msg);
                dj.emplace("code", json::JSON::str(dg.code));
                any.push_back(dj);
            }
            ps.push_all(doc.uri.clone(), any);
        }
    }

    fn rebuild_all(self: &mut Self, f: *mut stdio::FILE, incr: bool, rescan: bool) {
        let ef = Vector::<str>::new();
        let et = Vector::<str>::new();
        self.rebuild_all_with_disk(f, incr, rescan, &ef, &et);
    }

    fn rebuild_all_with_disk(
        self: &mut Self,
        f: *mut stdio::FILE,
        incr: bool,
        rescan: bool,
        disk_files: &Vector<str>,
        disk_texts: &Vector<str>,
    ) {
        self.drop_orphan_roots();
        let mut seeded = Vector::<bool>::new();
        for r in 0..self.roots.len() {
            let seed = self.roots.at(r).origin.len() == 0 && !self.roots.at(r).sweep && !self.roots.at(r).built;
            seeded.push(seed);
            if seed {
                let mut ps0 = PubSet { uris: Vector::<String>::new(), arrs: Vector::<json::JSON>::new() };
                self.build_root(r, &mut ps0, false);
            }
        }
        self.ensure_roots(rescan);
        let mut pending_batch_files: usize = 0;
        for r in 0..self.roots.len() {
            if self.is_batch(r) && !self.roots.at(r).built {
                pending_batch_files += self.roots.at(r).members.len();
            }
        }
        let sync_batches = pending_batch_files <= SYNC_SWEEP_MAX;
        let mut ps = PubSet { uris: Vector::<String>::new(), arrs: Vector::<json::JSON>::new() };
        for r in 0..self.roots.len() {
            if self.is_batch(r) {
                if self.roots.at(r).built {
                    self.publish_root_diags(r, &mut ps, "");
                } else if sync_batches {
                    let mut ps0 = PubSet { uris: Vector::<String>::new(), arrs: Vector::<json::JSON>::new() };
                    self.build_root(r, &mut ps0, false);
                    let mut diags = replace(&mut self.roots[r].diags, Vector::<analysis::DiagRec>::new());
                    let none = Vector::<str>::new();
                    let _ = analysis::borrowck_pending(&mut self.roots[r].pkg, &mut diags, &none, never_bc_stop, null);
                    self.roots[r].diags = diags;
                    self.evict_root(r);
                    self.publish_root_diags(r, &mut ps, "");
                }
            } else if r < seeded.len() && seeded[r] {
                self.publish_root_diags(r, &mut ps, "");
            } else {
                self.build_root_with_disk(r, &mut ps, incr, disk_files, disk_texts);
            }
        }
        self.publish_set(f, &mut ps);
        self.enforce_budget();
    }

    fn publish_set(self: &mut Self, f: *mut stdio::FILE, ps: &mut PubSet) {
        self.bc_unpublished = false;
        self.publish_manifest_diags(ps);
        self.publish_lir_diags(ps);
        for i in 0..ps.uris.len() {
            let mut params = json::JSON::object();
            params.emplace("uri", json::JSON::str(ps.uris.at(i).as_str()));
            self.tag_version(&mut params, ps.uris.at(i).as_str());
            params.emplace("diagnostics", replace(ps.arrs.index_mut(i), json::JSON::default()));
            notify(f, "textDocument/publishDiagnostics", &params);
        }
        let mut now = replace(&mut ps.uris, Vector::<String>::new());
        now.sort();
        for i in 0..self.published.len() {
            let old = self.published.at(i).as_str();
            if now.binary_search(self.published.at(i)).is_err() {
                let mut params = json::JSON::object();
                params.emplace("uri", json::JSON::str(old));
                self.tag_version(&mut params, old);
                params.emplace("diagnostics", json::JSON::array());
                notify(f, "textDocument/publishDiagnostics", &params);
            }
        }
        self.published = now;
    }

    fn republish(self: &mut Self, f: *mut stdio::FILE) {
        let mut ps = PubSet { uris: Vector::<String>::new(), arrs: Vector::<json::JSON>::new() };
        for r in 0..self.roots.len() {
            if self.roots.at(r).built {
                self.publish_root_diags(r, &mut ps, "");
            }
        }
        self.publish_set(f, &mut ps);
    }

    fn borrowck_round(self: &mut Self, f: *mut stdio::FILE, rd: &mut transport::Reader) {
        let mut stop = BcStop { rd: rd, queue: &mut self.queue, kind: &mut self.queue_kind, end: &mut self.input_end };
        let sp = ((&mut stop) as *mut BcStop) as *mut void;
        let mut todo = false;
        for r in 0..self.roots.len() {
            if !self.roots.at(r).built || self.roots.at(r).pkg.modules.len() == 0 {
                continue;
            }
            let pkg = &self.roots.at(r).pkg;
            let mut has_work = pkg.recur.stale;
            if !has_work {
                let np = pkg.bc_pending.len().min(pkg.modules.len());
                for m in 0..np {
                    if pkg.bc_pending[m] {
                        has_work = true;
                        break;
                    }
                }
            }
            if !has_work && self.docs.len() != 0 {
                for i in 0..self.docs.len() {
                    let mi = self.root_module(r, &self.docs.at(i).path);
                    if mi >= 0 && mi as usize < pkg.prove_owed.len() && pkg.prove_owed[mi as usize] {
                        has_work = true;
                        break;
                    }
                }
            }
            if !has_work {
                if self.is_batch(r) {
                    self.evict_root(r);
                }
                continue;
            }
            if !todo {
                let diags = replace(&mut self.roots[r].diags, Vector::<analysis::DiagRec>::new());
                let mut ovf = Vector::<str>::new();
                for i in 0..self.docs.len() {
                    ovf.push(&self.docs.at(i).path);
                }
                todo = analysis::borrowck_runnable(&mut self.roots[r].pkg, &diags, &ovf);
                self.roots[r].diags = diags;
            }
        }
        let mut changed = false;
        let mut checked = false;
        if todo {
            for r in 0..self.roots.len() {
                if !self.roots.at(r).built || self.roots.at(r).pkg.modules.len() == 0 {
                    continue;
                }
                if checked && bc_stop(sp, true) {
                    self.bc_unpublished = self.bc_unpublished || changed;
                    return;
                }
                let mut diags = replace(&mut self.roots[r].diags, Vector::<analysis::DiagRec>::new());
                let mut res = analysis::BcRound {};
                {
                    let mut ovf = Vector::<str>::new();
                    for i in 0..self.docs.len() {
                        ovf.push(&self.docs.at(i).path);
                    }
                    res = analysis::borrowck_pending(&mut self.roots[r].pkg, &mut diags, &ovf, bc_stop, sp);
                }
                self.roots[r].diags = diags;
                changed = changed || res.changed;
                checked = checked || res.checked;
                if res.canceled {
                    self.bc_unpublished = self.bc_unpublished || changed;
                    return;
                }
                if self.is_batch(r) && !self.roots.at(r).pkg.recur.stale {
                    let mut still = false;
                    let np = self.roots.at(r).pkg.bc_pending.len().min(self.roots.at(r).pkg.modules.len());
                    for m in 0..np {
                        if self.roots.at(r).pkg.bc_pending[m] {
                            still = true;
                            break;
                        }
                    }
                    if !still {
                        self.evict_root(r);
                    }
                }
            }
        }
        self.bc_unpublished = self.bc_unpublished || changed;
        if self.bc_unpublished && !bc_stop(sp, false) {
            self.republish(f);
        }
        for r in 0..self.roots.len() {
            if !self.is_batch(r) || self.roots.at(r).built || self.roots.at(r).members.len() == 0 {
                continue;
            }
            if bc_stop(sp, true) {
                return;
            }
            let rd_s = self.roots.at(r).root_dir.clone();
            let ad_s = self.roots.at(r).alt_dir.clone();
            let mut diags = Vector::<analysis::DiagRec>::new();
            let mut sreq = loader::StopReq { poll_fn: Some(batch_poll_stop), poll_ctx: sp };
            loader::set_stop(&mut sreq);
            let pkg = analysis::compile_batch(
                &self.roots.at(r).members,
                &rd_s,
                &ad_s,
                &self.std_dir,
                self.target,
                Vector::<String>::new(),
                Vector::<String>::new(),
                &mut diags,
            );
            loader::set_stop(null);
            if sreq.stopped || pkg.modules.len() == 0 {
                return;
            }
            self.install_built_pkg(r, pkg, diags);
            let mut bdiags = replace(&mut self.roots[r].diags, Vector::<analysis::DiagRec>::new());
            let none = Vector::<str>::new();
            let bres = analysis::borrowck_pending(&mut self.roots[r].pkg, &mut bdiags, &none, bc_stop, sp);
            self.roots[r].diags = bdiags;
            if bres.canceled {
                self.bc_unpublished = true;
                return;
            }
            self.evict_root(r);
            self.bc_unpublished = true;
            if !bc_stop(sp, true) {
                self.republish(f);
            } else {
                return;
            }
        }
    }

    fn enforce_budget(self: &mut Self) {
        let mut mb = self.budget_mb;
        if mb <= 0 {
            switch stdlib::get_env("SC_LSP_BUDGET_MB") {
                Some(e) => {
                    mb = e.as_str().parse_i32().unwrap_or(0);
                },
                None => {
                    return;
                },
            }
        }
        if mb <= 0 {
            return;
        }
        let budget = mb as usize * 1048576;
        let mut total: usize = 0;
        for r in 0..self.roots.len() {
            total += self.roots.at(r).pkg.retained_bytes();
        }
        while total > budget {
            let mut pick: i64 = -1;
            let mut oldest: u64 = 0xFFFFFFFFFFFFFFFF;
            for r in 0..self.roots.len() {
                if self.roots.at(r).pkg.modules.len() == 0 {
                    continue;
                }
                let closed_pf = self.roots.at(r).origin.len() != 0 && !self.doc_open(&self.roots.at(r).origin);
                if (self.is_batch(r) || closed_pf) && self.roots.at(r).last_used < oldest {
                    oldest = self.roots.at(r).last_used;
                    pick = r as i64;
                }
            }
            if pick < 0 {
                break;
            }
            let b = self.roots.at(pick as usize).pkg.retained_bytes();
            self.evict_root(pick as usize);
            total -= b;
        }
    }

    fn abs_under(base: str, rel: str) String {
        if rel.len() != 0 && (rel[0] == b'/' || rel.len() > 2 && rel[1] == b':') {
            return String::from_str(rel);
        }
        let mut out = String::from_str(base);
        out.push_byte(b'/');
        out.push_str(rel);
        return out;
    }

    fn add_folder_root(self: &mut Self, folder: str, primary: bool) {
        let at = if primary {
            0
        } else {
            -1
        };
        if self.add_manifest_root(folder, at) && primary {
            self.has_manifest = true;
        }
    }

    fn add_manifest_root(self: &mut Self, folder: str, at: i32) bool {
        let mp = Server::abs_under(folder, "build.toml");
        let mano = bman::load(&mp, false);
        if mano.is_none() {
            return false;
        }
        let man = mano.unwrap();
        let rf = Server::abs_under(folder, &man.root);
        let rd = String::from_str(loader::dirname_of(&rf));
        let r = Root { ws: String::from_str(folder), root_file: rf, root_dir: rd, pkg: loader::Package::new() };
        if at >= 0 {
            self.roots.insert(at as usize, r);
        } else {
            self.roots.push(r);
        }
        self.set_out_skip(folder, &man.out_dir);
        return true;
    }

    fn on_initialize(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        if let Some(params) = req.value("params") {
            if let Some(wfs) = params.value("workspaceFolders") {
                if wfs.is_array() {
                    for i in 0..wfs.size() {
                        let u = wfs.at(i).value_str("uri");
                        if u.len() != 0 {
                            let p = text::uri_to_path(u);
                            self.folders.push(analysis::canon_path(&p));
                        }
                    }
                }
            }
            if self.folders.len() == 0 {
                let ru = params.value_str("rootUri");
                if ru.len() != 0 {
                    let p = text::uri_to_path(ru);
                    self.folders.push(analysis::canon_path(&p));
                } else {
                    let rp = params.value_str("rootPath");
                    if rp.len() != 0 {
                        self.folders.push(analysis::canon_path(rp));
                    }
                }
            }
            self.parent_pid = params.value_i64("processId", 0);
            if let Some(io) = params.value("initializationOptions") {
                let mr = io.value_i64("maxResults", 0);
                if mr > 0 {
                    self.max_results = mr as usize;
                }
                self.budget_mb = io.value_i64("budgetMb", 0);
            }
            if let Some(caps) = params.value("capabilities") {
                if let Some(td) = caps.value("textDocument") {
                    if let Some(ds) = td.value("documentSymbol") {
                        self.cap_hier_symbols = ds.value_bool("hierarchicalDocumentSymbolSupport");
                    }
                    self.cap_pull_diags = td.value("diagnostic").is_some();
                    if let Some(st) = td.value("semanticTokens") {
                        if let Some(rq) = st.value("requests") {
                            if let Some(fl) = rq.value("full") {
                                self.cap_delta_tokens = fl.value_bool("delta");
                            }
                        }
                    }
                    if let Some(ca) = td.value("codeAction") {
                        self.cap_action_literals = ca.value("codeActionLiteralSupport").is_some();
                        if let Some(rs) = ca.value("resolveSupport") {
                            if let Some(props) = rs.value("properties") {
                                if props.is_array() {
                                    for i in 0..props.size() {
                                        if props.at(i).is_string() && props.at(i).get_str() == "edit" {
                                            self.cap_action_resolve = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(wc) = caps.value("workspace") {
                    if let Some(we) = wc.value("workspaceEdit") {
                        self.cap_doc_changes = we.value_bool("documentChanges");
                    }
                    if let Some(dw) = wc.value("didChangeWatchedFiles") {
                        self.cap_watch_dynreg = dw.value_bool("dynamicRegistration");
                    }
                }
            }
        }
        if self.folders.len() != 0 {
            self.ws_root = self.folders.at(0).clone();
        }
        for i in 0..self.folders.len() {
            let folder = self.folders.at(i).clone();
            self.add_folder_root(&folder, i == 0);
        }
        self.initialized = true;
        let caps = capabilities_with(self.cap_pull_diags, self.cap_delta_tokens, self.cap_action_resolve);
        respond_raw(f, req.at_key("id"), &caps);
    }

    fn on_did_open(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        if let Some(params) = req.value("params") {
            let tdo = params.value("textDocument");
            if tdo.is_none() {
                return;
            }
            let td = tdo.unwrap();
            let uri = td.value_str("uri");
            let p = uri_doc_path(uri);
            let di = self.find_doc(uri);
            let known = !p.ends_with(".spc") || self.is_known_file(&p);
            if di >= 0 {
                self.docs[di as usize].txt = String::from_str(td.value_str("text"));
                self.docs[di as usize].version = td.value_i64("version", 0);
            } else {
                self.docs.push(
                    Doc {
                        uri: String::from_str(uri),
                        path: p,
                        txt: String::from_str(td.value_str("text")),
                        version: td.value_i64("version", 0),
                    },
                );
            }
            self.rebuild_all(f, true, !known);
        }
    }

    fn apply_change(txt: &mut String, ch: &json::JSON) bool {
        let ro = ch.value("range");
        if ro.is_none() {
            let mut nt = String::from_str(ch.value_str("text"));
            *txt = replace(&mut nt, String::new());
            return true;
        }
        let rv = ro.unwrap();
        let so = rv.value("start");
        let eo = rv.value("end");
        if so.is_none() || eo.is_none() {
            return false;
        }
        let sl = so.unwrap().value_i64("line", -1);
        let sc = so.unwrap().value_i64("character", -1);
        let el = eo.unwrap().value_i64("line", -1);
        let ec = eo.unwrap().value_i64("character", -1);
        if sl < 0 || sc < 0 || el < 0 || ec < 0 || el < sl || el == sl && ec < sc {
            return false;
        }
        let src = txt.as_str();
        let ls = text::line_starts(src);
        if sl as usize >= ls.len() || el as usize >= ls.len() {
            return false;
        }
        let s = text::pos_to_offset(src, &ls, sl as u32, sc as u32);
        let e = text::pos_to_offset(src, &ls, el as u32, ec as u32);
        if e < s || e as usize > src.len() {
            return false;
        }
        let mut out = String::with_capacity(src.len() + ch.value_str("text").len());
        out.push_str(src.slice(0, s as usize));
        out.push_str(ch.value_str("text"));
        out.push_str(src.slice(e as usize, src.len()));
        *txt = replace(&mut out, String::new());
        return true;
    }

    fn apply_did_change(self: &mut Self, req: &json::JSON) bool {
        if let Some(params) = req.value("params") {
            let tdo = params.value("textDocument");
            if tdo.is_none() {
                return false;
            }
            let td = tdo.unwrap();
            let uri = td.value_str("uri");
            let di = self.find_doc(uri);
            if di < 0 {
                return false;
            }
            if let Some(ch) = params.value("contentChanges") {
                if ch.is_array() && ch.size() != 0 {
                    let mut txt = self.docs.at(di as usize).txt.clone();
                    let mut ok = true;
                    for i in 0..ch.size() {
                        if !Server::apply_change(&mut txt, ch.at(i)) {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        eprintln("lsp: dropped didChange with an invalid range for {}", uri);
                        return false;
                    }
                    self.docs[di as usize].txt = txt;
                    self.docs[di as usize].version = td.value_i64("version", 0);
                    return true;
                }
            }
        }
        return false;
    }

    fn on_did_change(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE, rd: &mut transport::Reader) {
        if !self.apply_did_change(req) {
            return;
        }
        for _ in 0..FOLD_MAX {
            let mut msg = String::new();
            if self.queue.len() != 0 {
                if self.queue_kind[0] != Q_EDIT {
                    break;
                }
                let _ = self.queue_kind.remove(0);
                msg = self.queue.remove(0).unwrap();
            } else {
                if self.input_end || !rd.pending() {
                    break;
                }
                let msgo = transport::read_message(rd);
                if msgo.is_none() {
                    self.input_end = true;
                    break;
                }
                msg = msgo.unwrap();
                let kd = msg_kind(&msg);
                if kd != Q_EDIT {
                    self.queue.push(msg);
                    self.queue_kind.push(kd);
                    break;
                }
            }
            switch json::parse(&msg) {
                Ok(v) => {
                    self.revision += 1;
                    let _ = self.apply_did_change(&v);
                },
                Err(_) => {},
            }
        }
        self.rebuild_all(f, true, false);
    }

    fn on_did_close(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        if let Some(params) = req.value("params") {
            let tdo = params.value("textDocument");
            if tdo.is_none() {
                return;
            }
            let uri = tdo.unwrap().value_str("uri");
            let di = self.find_doc(uri);
            let mut closed_path = String::new();
            let mut closed_txt = String::new();
            if di >= 0 {
                let mut doc = self.docs.remove(di as usize).unwrap();
                closed_path = replace(&mut doc.path, String::new());
                closed_txt = replace(&mut doc.txt, String::new());
            }
            self.token_cache_drop(uri);
            if closed_path.len() == 0 || !closed_path.as_str().ends_with(".spc") {
                self.rebuild_all(f, true, false);
                self.trim_idle_roots();
                return;
            }
            let mut had_pf = false;
            for r in 0..self.roots.len() {
                if self.roots.at(r).origin.as_str() == closed_path.as_str() {
                    had_pf = true;
                    break;
                }
            }
            if had_pf {
                self.rebuild_all(f, true, false);
                self.trim_idle_roots();
                return;
            }
            switch loader::read_file(&closed_path) {
                Some(disk) => {
                    if disk.as_str() == closed_txt.as_str() {
                        self.rebuild_all(f, true, false);
                    } else {
                        let mut df = Vector::<str>::new();
                        let mut dt = Vector::<str>::new();
                        df.push(&closed_path);
                        dt.push(&disk);
                        self.rebuild_all_with_disk(f, true, false, &df, &dt);
                    }
                },
                None => {
                    self.rebuild_all(f, false, true);
                },
            }
            self.trim_idle_roots();
        }
    }

    fn trim_idle_roots(self: &mut Self) {
        for r in 0..self.roots.len() {
            if self.roots.at(r).pkg.modules.len() == 0 {
                continue;
            }
            let mut has_open = false;
            for d in 0..self.docs.len() {
                if self.root_module(r, &self.docs.at(d).path) >= 0 {
                    has_open = true;
                    break;
                }
            }
            if !has_open {
                analysis::clear_prove_cache(&mut self.roots[r].pkg);
            }
        }
        Global::trim();
    }

    fn locate(self: &mut Self, req: &json::JSON) Hit {
        let mut pos: Option<&json::JSON> = None;
        if let Some(params) = req.value("params") {
            pos = params.value("position");
        }
        if pos.is_none() {
            return Hit {};
        }
        let mut h = self.doc_hit(doc_uri(req));
        if h.ok {
            let pv = pos.unwrap();
            let src = self.roots.at(h.r).pkg.source_of(h.m);
            h.off = text::pos_to_offset_direct(src, pv.value_i64("line", 0) as u32, pv.value_i64("character", 0) as u32);
            h.end = h.off;
        }
        return h;
    }

    fn locate_range(self: &mut Self, req: &json::JSON) Hit {
        let mut h = self.doc_hit(doc_uri(req));
        let mut ro: Option<&json::JSON> = None;
        if let Some(params) = req.value("params") {
            ro = params.value("range");
        }
        if !h.ok || ro.is_none() {
            return Hit {};
        }
        let rv = ro.unwrap();
        let src = self.roots.at(h.r).pkg.source_of(h.m);
        if let Some(v) = rv.value("start") {
            h.off = text::pos_to_offset_direct(src, v.value_i64("line", 0) as u32, v.value_i64("character", 0) as u32);
        } else {
            h.off = 0;
        }
        if let Some(v) = rv.value("end") {
            h.end = text::pos_to_offset_direct(src, v.value_i64("line", 0) as u32, v.value_i64("character", 0) as u32);
        } else {
            h.end = 0;
        }
        return h;
    }

    fn doc_hit(self: &mut Self, uri: str) Hit {
        if uri.len() == 0 {
            return Hit {};
        }
        let di = self.find_doc(uri);
        let r = if di >= 0 {
            self.owning_root(&self.docs.at(di as usize).path)
        } else {
            let path = uri_doc_path(uri);
            self.owning_root(&path)
        };
        if r < 0 {
            return Hit {};
        }
        let m = if di >= 0 {
            self.root_module(r as usize, &self.docs.at(di as usize).path)
        } else {
            let path = uri_doc_path(uri);
            self.root_module(r as usize, &path)
        };
        if m < 0 {
            return Hit {};
        }
        analysis::ensure_bodies(&mut self.roots[r as usize].pkg, m as usize);
        return Hit { ok: true, r: r as usize, m: m as usize };
    }

    fn loc_json(self: &Self, r: usize, l: &feat::Loc, lm: &mut LsMemo) json::JSON {
        let src = self.roots.at(r).pkg.source_of(l.module as usize);
        lm.update(r, l.module, src);
        let mut o = json::JSON::object();
        o.emplace("uri", json::JSON::string(text::path_to_uri(self.roots.at(r).files.at(l.module as usize).as_str())));
        o.emplace("range", range_json(src, &lm.ls, l.start, l.end - l.start));
        return o;
    }

    const fn manifest_hit(self: &Self, req: &json::JSON, off: &mut usize) i32 {
        let po = req.value("params");
        if po.is_none() {
            return -1;
        }
        let params = po.unwrap();
        let tdo = params.value("textDocument");
        if tdo.is_none() {
            return -1;
        }
        let uri = tdo.unwrap().value_str("uri");
        let di = self.find_doc(uri);
        if di < 0 || !is_manifest_path(&self.docs.at(di as usize).path) {
            return -1;
        }
        let pos = params.value("position");
        if pos.is_none() {
            return -1;
        }
        let p = pos.unwrap();
        let src = self.docs.at(di as usize).txt.as_str();
        *off = text::pos_to_offset_direct(src, p.value_i64("line", 0) as u32, p.value_i64("character", 0) as u32) as usize;
        return di;
    }

    fn on_hover(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut moff: usize = 0;
        let mdi = self.manifest_hit(req, &mut moff);
        if mdi >= 0 {
            let doc = btoml::hover(&self.docs.at(mdi as usize).txt, moff);
            if doc.len() == 0 {
                respond_null(f, req);
                return;
            }
            let mut contents = json::JSON::object();
            contents.emplace("kind", json::JSON::str("markdown"));
            contents.emplace("value", json::JSON::string(doc));
            let mut res = json::JSON::object();
            res.emplace("contents", contents);
            respond(f, req.at_key("id"), &res);
            return;
        }
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        switch feat::hover(&self.roots.at(h.r).pkg, h.m, h.off) {
            Some(md) => {
                let mut contents = json::JSON::object();
                contents.emplace("kind", json::JSON::str("markdown"));
                contents.emplace("value", json::JSON::string(md));
                let mut res = json::JSON::object();
                res.emplace("contents", contents);
                respond(f, req.at_key("id"), &res);
            },
            None => {
                respond_null(f, req);
            },
        }
    }

    fn on_definition(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE, of_type: bool) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let pkg = &self.roots.at(h.r).pkg;
        let lo = if of_type {
            feat::type_definition(pkg, h.m, h.off)
        } else {
            feat::definition(pkg, h.m, h.off)
        };
        switch lo {
            Some(l) => {
                let mut lm = LsMemo::new();
                let lj = self.loc_json(h.r, &l, &mut lm);
                respond(f, req.at_key("id"), &lj);
            },
            None => {
                respond_null(f, req);
            },
        }
    }

    fn collect_refs(self: &mut Self, r0: usize, d: astn::DefId, include_decl: bool, out: &mut Vector<RefHit>) {
        analysis::hydrate_refs(&mut self.roots[r0].pkg, d);
        let locs0 = feat::references_of_def(&self.roots.at(r0).pkg, d, include_decl);
        for i in 0..locs0.len() {
            out.push(RefHit { r: r0 as u32, m: locs0.at(i).module, s: locs0.at(i).start, e: locs0.at(i).end });
        }
        if astn::Ast::in_body(d.node) {
            return;
        }
        let keyo = feat::sym_key(&self.roots.at(r0).pkg, d);
        if keyo.is_none() {
            return;
        }
        let key = keyo.unwrap();
        let kfile = self.roots.at(r0).files.at(d.module as usize).clone();
        let mut cross = false;
        for r2 in 0..self.roots.len() {
            if r2 == r0 || !self.roots.at(r2).built || self.roots.at(r2).pkg.modules.len() == 0 {
                continue;
            }
            let m2 = self.root_module(r2, &kfile);
            if m2 < 0 {
                continue;
            }
            let dn = feat::find_decl_by_key(&self.roots.at(r2).pkg, m2 as usize, key.kind, &key.name);
            if dn == astn::NODE_NONE {
                continue;
            }
            let d2 = astn::DefId { module: m2 as astn::ModuleId, node: dn };
            analysis::hydrate_refs(&mut self.roots[r2].pkg, d2);
            let locs = feat::references_of_def(&self.roots.at(r2).pkg, d2, include_decl);
            if locs.len() != 0 {
                cross = true;
            }
            for i in 0..locs.len() {
                out.push(RefHit { r: r2 as u32, m: locs.at(i).module, s: locs.at(i).start, e: locs.at(i).end });
            }
        }
        if !cross {
            return;
        }
        let mut keyed = Vector::<KeyedHit>::new();
        keyed.reserve(out.len());
        for i in 0..out.len() {
            let a = *out.at(i);
            keyed.push(KeyedHit { path: self.roots.at(a.r as usize).files.at(a.m as usize).clone(), h: a });
        }
        keyed.sort_by(|x: &KeyedHit, y: &KeyedHit| keyed_hit_cmp(x, y));
        out.clear();
        for i in 0..keyed.len() {
            if i > 0 && keyed.at(i).h.s == keyed.at(i - 1).h.s && keyed.at(i).h.e == keyed.at(i - 1).h.e && keyed.at(i).path.as_str() == keyed.at(
                i - 1,
            ).path.as_str() {
                continue;
            }
            out.push(keyed.at(i).h);
        }
    }

    fn on_references(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let mut include_decl = false;
        if let Some(params) = req.value("params") {
            if let Some(ctx) = params.value("context") {
                include_decl = ctx.value_bool("includeDeclaration");
            }
        }
        let d = feat::def_at(&self.roots.at(h.r).pkg, h.m, h.off);
        let mut hits = Vector::<RefHit>::new();
        if d.node != astn::NODE_NONE {
            self.collect_refs(h.r, d, include_decl, &mut hits);
        }
        if hits.len() > self.max_results {
            hits.truncate(self.max_results);
        }
        let mut arr = json::JSON::array();
        let mut lm = LsMemo::new();
        for i in 0..hits.len() {
            let rh = *hits.at(i);
            let l = feat::Loc { module: rh.m, start: rh.s, end: rh.e };
            arr.push_back(self.loc_json(rh.r as usize, &l, &mut lm));
        }
        respond(f, req.at_key("id"), &arr);
    }

    const fn self_def_file(self: &Self, r: usize, m: usize) str {
        return self.roots.at(r).files.at(m).as_str();
    }

    const fn in_workspace(self: &Self, path: str) bool {
        return self.folder_of(path).len() != 0;
    }

    fn on_prepare_rename(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut h = Hit { ok: false, r: 0, m: 0, off: 0, end: 0 };
        let mut d = astn::DefId { module: 0, node: astn::NODE_NONE };
        if !self.resolve_def(req, f, false, &mut h, &mut d) {
            return;
        }
        let pkg = &self.roots.at(h.r).pkg;
        let def_file = self.self_def_file(h.r, d.module as usize);
        if !self.in_workspace(def_file) {
            respond_null(f, req);
            return;
        }
        let spo = feat::cursor_ref_span(pkg, h.m, h.off);
        if spo.is_none() {
            respond_null(f, req);
            return;
        }
        let sp = spo.unwrap();
        let src = pkg.source_of(h.m);
        let ls = text::line_starts(src);
        let mut res = json::JSON::object();
        res.emplace("range", range_json(src, &ls, sp.start, sp.end - sp.start));
        res.emplace("placeholder", json::JSON::str(src.slice(sp.start as usize, sp.end as usize)));
        respond(f, req.at_key("id"), &res);
    }

    fn on_rename(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let mut new_name = "";
        if let Some(params) = req.value("params") {
            new_name = params.value_str("newName");
        }
        if !feat::valid_ident(new_name) {
            send_error(f, req.at_key("id"), -32803, "the new name is not a valid identifier");
            return;
        }
        let pkg = &self.roots.at(h.r).pkg;
        let d = feat::def_at(pkg, h.m, h.off);
        if d.node == astn::NODE_NONE {
            respond_null(f, req);
            return;
        }
        let def_file = self.self_def_file(h.r, d.module as usize);
        if !self.in_workspace(def_file) {
            send_error(f, req.at_key("id"), -32803, "cannot rename: the definition is outside the workspace (std/ffi)");
            return;
        }
        let mut related = Vector::<astn::DefId>::new();
        feat::related_decls(pkg, d, &mut related);
        for i in 0..related.len() {
            let conflict = feat::rename_conflict(pkg, *related.at(i), new_name);
            if conflict.len() != 0 {
                send_error(f, req.at_key("id"), -32803, &conflict);
                return;
            }
            let rf = self.self_def_file(h.r, related.at(i).module as usize);
            if !self.in_workspace(rf) {
                send_error(f, req.at_key("id"), -32803, "cannot rename: a related definition is outside the workspace");
                return;
            }
        }
        let mut hits = Vector::<RefHit>::new();
        for i in 0..related.len() {
            self.collect_refs(h.r, *related.at(i), true, &mut hits);
        }
        if hits.len() == 0 {
            respond_null(f, req);
            return;
        }
        let mut files = Vector::<String>::new();
        let mut per = Vector::<Vector<RefHit>>::new();
        for i in 0..hits.len() {
            let rh = *hits.at(i);
            let fp = self.roots.at(rh.r as usize).files.at(rh.m as usize).as_str();
            if !self.in_workspace(fp) {
                continue;
            }
            let mut idx: i64 = -1;
            for k in 0..files.len() {
                if files.at(k).as_str() == fp {
                    idx = k as i64;
                }
            }
            if idx < 0 {
                files.push(String::from_str(fp));
                per.push(Vector::<RefHit>::new());
                idx = files.len() as i64 - 1;
            }
            per[idx as usize].push(rh);
        }
        let mut doc_changes = json::JSON::array();
        let mut changes = json::JSON::object();
        for k in 0..files.len() {
            let g = &mut per[k];
            g.sort_by(
                fn(x: &RefHit, y: &RefHit) i32 {
                    if x.s != y.s {
                        return y.s.cmp(&x.s);
                    }
                    return y.e.cmp(&x.e);
                },
            );
            for a in 1..g.len() {
                if g.at(a).e > g.at(a - 1).s {
                    send_error(f, req.at_key("id"), -32803, "rename would produce overlapping edits");
                    return;
                }
            }
            let rh0 = *g.at(0);
            let src = self.roots.at(rh0.r as usize).pkg.source_of(rh0.m as usize);
            let ls = text::line_starts(src);
            let uri = text::path_to_uri(files.at(k).as_str());
            let mut edits = json::JSON::array();
            for a in 0..g.len() {
                let rh = *g.at(a);
                let mut te = json::JSON::object();
                te.emplace("range", range_json(src, &ls, rh.s, rh.e - rh.s));
                te.emplace("newText", json::JSON::str(new_name));
                edits.push_back(te);
            }
            if self.cap_doc_changes {
                let mut td = json::JSON::object();
                td.emplace("uri", json::JSON::str(&uri));
                let di = self.find_doc(&uri);
                if di >= 0 {
                    td.emplace("version", json::JSON::integer(self.docs.at(di as usize).version));
                } else {
                    td.emplace("version", json::JSON::default());
                }
                let mut de = json::JSON::object();
                de.emplace("textDocument", td);
                de.emplace("edits", edits);
                doc_changes.push_back(de);
            } else {
                changes.emplace(&uri, edits);
            }
        }
        let mut we = json::JSON::object();
        if self.cap_doc_changes {
            we.emplace("documentChanges", doc_changes);
        } else {
            we.emplace("changes", changes);
        }
        respond(f, req.at_key("id"), &we);
    }

    fn on_formatting(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let di = self.find_doc(doc_uri(req));
        if di < 0 {
            respond_null(f, req);
            return;
        }
        let doc = self.docs.index_mut(di as usize);
        let mut formatted = String::new();
        if !dutil::format_source(&mut doc.txt, &doc.path, 120, &mut formatted) {
            respond_null(f, req);
            return;
        }
        let mut arr = json::JSON::array();
        if formatted.as_str() != doc.txt.as_str() {
            let src = doc.txt.as_str();
            let ls = text::line_starts(src);
            let mut te = json::JSON::object();
            te.emplace("range", range_json(src, &ls, 0, src.len() as u32));
            te.emplace("newText", json::JSON::string(formatted));
            arr.push_back(te);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn encode_tokens(src: str, toks: &Vector<feat::Tok>, w_start: u32, w_end: u32) Vector<u32> {
        let ls = text::line_starts(src);
        let mut data = Vector::<u32>::new();
        let mut prev_line: u32 = 0;
        let mut prev_char: u32 = 0;
        for i in 0..toks.len() {
            let t = toks.at(i);
            if t.end <= w_start || t.start >= w_end {
                continue;
            }
            let pos = text::offset_to_pos(src, &ls, t.start);
            let mut dc = pos.character;
            if pos.line == prev_line {
                dc = pos.character - prev_char;
            }
            data.push(pos.line - prev_line);
            data.push(dc);
            data.push(text::utf16_len(src, t.start, t.end));
            data.push(t.ty as u32);
            data.push(t.mods);
            prev_line = pos.line;
            prev_char = pos.character;
        }
        return data;
    }

    fn token_data(self: &Self, r: usize, m: usize, w_start: u32, w_end: u32) Vector<u32> {
        let pkg = &self.roots.at(r).pkg;
        let toks = feat::semantic_tokens(pkg, m);
        return Server::encode_tokens(pkg.source_of(m), &toks, w_start, w_end);
    }

    fn lir_token_data(self: &Self, di: usize, req: &json::JSON, ranged: bool) Vector<u32> {
        let src = self.docs.at(di).txt.as_str();
        let mut w_start: u32 = 0;
        let mut w_end = src.len() as u32;
        if ranged {
            if let Some(params) = req.value("params") {
                if let Some(rv) = params.value("range") {
                    if let Some(v) = rv.value("start") {
                        w_start = text::pos_to_offset_direct(
                            src,
                            v.value_i64("line", 0) as u32,
                            v.value_i64("character", 0) as u32,
                        );
                    }
                    if let Some(v) = rv.value("end") {
                        w_end = text::pos_to_offset_direct(
                            src,
                            v.value_i64("line", 0) as u32,
                            v.value_i64("character", 0) as u32,
                        );
                    }
                }
            }
        }
        let toks = llir::semantic_tokens(src);
        return Server::encode_tokens(src, &toks, w_start, w_end);
    }

    const fn data_json(data: &Vector<u32>) json::JSON {
        let mut arr = json::JSON::array();
        arr.reserve(data.len());
        for i in 0..data.len() {
            arr.push_back(json::JSON::integer(*data.at(i)));
        }
        return arr;
    }

    const fn token_slot(self: &Self, uri: str) usize {
        for i in 0..self.tok_uris.len() {
            if self.tok_uris.at(i).as_str() == uri {
                return i;
            }
        }
        return self.tok_uris.len();
    }

    fn token_cache_put(self: &mut Self, uri: str, data: Vector<u32>) u64 {
        self.tok_next += 1;
        let id = self.tok_next;
        let i = self.token_slot(uri);
        if i < self.tok_uris.len() {
            self.tok_ids.set(i, id);
            self.tok_data.set(i, data);
            return id;
        }
        self.tok_uris.push(String::from_str(uri));
        self.tok_ids.push(id);
        self.tok_data.push(data);
        return id;
    }

    const fn token_cache_drop(self: &mut Self, uri: str) {
        let i = self.token_slot(uri);
        if i < self.tok_uris.len() {
            let _ = self.tok_uris.swap_remove(i);
            let _ = self.tok_ids.swap_remove(i);
            let _ = self.tok_data.swap_remove(i);
        }
    }

    fn respond_tokens_full(
        self: &mut Self,
        req: &json::JSON,
        f: *mut stdio::FILE,
        uri: str,
        data: Vector<u32>,
        cache: bool,
    ) {
        let dj = Server::data_json(&data);
        let mut res = json::JSON::object();
        if cache {
            let id = self.token_cache_put(uri, data);
            let mut ids = String::new();
            ids.push_u64(id);
            res.emplace("resultId", json::JSON::string(ids));
        }
        res.emplace("data", dj);
        respond(f, req.at_key("id"), &res);
    }

    fn on_semantic_tokens(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE, ranged: bool) {
        let uri = doc_uri(req);
        let di = self.find_doc(uri);
        if di >= 0 && is_lir_path(&self.docs.at(di as usize).path) {
            let data = self.lir_token_data(di as usize, req, ranged);
            self.respond_tokens_full(req, f, uri, data, !ranged && self.cap_delta_tokens);
            return;
        }
        let h = self.doc_hit(uri);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let src_len = self.roots.at(h.r).pkg.modules.at(h.m).orig_source().len();
        let mut w_start: u32 = 0;
        let mut w_end = src_len as u32;
        if ranged {
            let rh = self.locate_range(req);
            if rh.ok {
                w_start = rh.off;
                w_end = rh.end;
            }
        }
        let data = self.token_data(h.r, h.m, w_start, w_end);
        self.respond_tokens_full(req, f, uri, data, !ranged && self.cap_delta_tokens);
    }

    fn on_semantic_tokens_delta(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let uri = doc_uri(req);
        let mut prev_id = "";
        if let Some(params) = req.value("params") {
            prev_id = params.value_str("previousResultId");
        }
        let di = self.find_doc(uri);
        let data = if di >= 0 && is_lir_path(&self.docs.at(di as usize).path) {
            self.lir_token_data(di as usize, req, false)
        } else {
            let h = self.doc_hit(uri);
            if !h.ok {
                respond_null(f, req);
                return;
            }
            let src_len = self.roots.at(h.r).pkg.modules.at(h.m).orig_source().len();
            self.token_data(h.r, h.m, 0, src_len as u32)
        };
        let mut have_prev = false;
        let mut old = Vector::<u32>::new();
        let slot = self.token_slot(uri);
        if slot < self.tok_uris.len() {
            let mut ids = String::new();
            ids.push_u64(*self.tok_ids.at(slot));
            if ids.as_str() == prev_id {
                have_prev = true;
                old = replace(self.tok_data.index_mut(slot), Vector::<u32>::new());
            }
        }
        if !have_prev {
            self.respond_tokens_full(req, f, uri, data, true);
            return;
        }
        let mut p: usize = 0;
        while p < old.len() && p < data.len() && *old.at(p) == *data.at(p) {
            p += 1;
        }
        let mut s: usize = 0;
        while s < old.len() - p && s < data.len() - p && *old.at(old.len() - 1 - s) == *data.at(data.len() - 1 - s) {
            s += 1;
        }
        let mut edits = json::JSON::array();
        if p != old.len() || old.len() != data.len() {
            let mut ed = json::JSON::object();
            ed.emplace("start", json::JSON::integer(p as i64));
            ed.emplace("deleteCount", json::JSON::integer((old.len() - p - s) as i64));
            let mut ins = json::JSON::array();
            for i in p..data.len() - s {
                ins.push_back(json::JSON::integer(*data.at(i)));
            }
            ed.emplace("data", ins);
            edits.push_back(ed);
        }
        let id = self.token_cache_put(uri, data);
        let mut ids = String::new();
        ids.push_u64(id);
        let mut res = json::JSON::object();
        res.emplace("resultId", json::JSON::string(ids));
        res.emplace("edits", edits);
        respond(f, req.at_key("id"), &res);
    }

    fn probe_text(txt: str, off: u32, variant: i32) String {
        let mut synth = String::with_capacity(txt.len() + 9);
        synth.push_str(txt.slice(0, off as usize));
        synth.push_str("__lsp_c");
        if variant == 1 {
            synth.push_byte(b';');
        } else if variant == 2 {
            synth.push_byte(b'>');
        }
        synth.push_str(txt.slice(off as usize, txt.len()));
        return synth;
    }

    fn probe_parses(synth: &String, file: str) bool {
        let mut ns = synth.clone();
        let mut lx = lex::Lexer::new(&mut ns, file);
        lx.scan_tokens();
        if lx.has_errors() {
            return false;
        }
        let mut ps = par::Parser::new(lx.take_tokens(), &ns, file);
        ps.build_ast();
        return !ps.has_errors();
    }

    fn complete_via_probe(self: &mut Self, path: str, txt: str, off: u32, member: bool) Vector<feat::CompItem> {
        let r = self.owning_root(path);
        let mut slot: usize = self.docs.len();
        for i in 0..self.docs.len() {
            if self.docs.at(i).path.as_str() == path {
                slot = i;
            }
        }
        if r < 0 || slot == self.docs.len() || stdlib::getenv("SC_LSP_NO_INCR") != null {
            return self.complete_via_fresh_probe(path, txt, off, member);
        }
        let ru = r as usize;
        let m = self.root_module(ru, path);
        let mut variant = 0;
        let mut synth = String::new();
        while variant < PROBE_VARIANTS {
            synth = Server::probe_text(txt, off, variant);
            if Server::probe_parses(&synth, path) {
                break;
            }
            variant += 1;
        }
        if variant == PROBE_VARIANTS {
            return Vector::<feat::CompItem>::new();
        }
        if m >= 0 {
            let sv = analysis::probe_begin(&mut self.roots[ru].pkg, self.target, m as usize, &synth);
            if sv.ok {
                let out = if member {
                    feat::complete_member(&self.roots.at(ru).pkg, m as usize, off)
                } else {
                    feat::complete_general(&self.roots.at(ru).pkg, m as usize, off)
                };
                analysis::probe_end(&mut self.roots[ru].pkg, m as usize, sv);
                return out;
            }
        }
        return self.complete_via_fresh_probe(path, txt, off, member);
    }

    fn complete_via_fresh_probe(self: &Self, path: str, txt: str, off: u32, member: bool) Vector<feat::CompItem> {
        let mut out = Vector::<feat::CompItem>::new();
        let mut variant = 0;
        let mut last = 1;
        for v in 0..PROBE_VARIANTS {
            let synth = Server::probe_text(txt, off, v);
            if Server::probe_parses(&synth, path) {
                variant = v;
                last = v;
                break;
            }
        }
        while variant <= last {
            let synth = Server::probe_text(txt, off, variant);
            let mut ovf = Vector::<String>::new();
            let mut ovt = Vector::<String>::new();
            for i in 0..self.docs.len() {
                ovf.push(self.docs.at(i).path.clone());
                if self.docs.at(i).path.as_str() == path {
                    ovt.push(synth.clone());
                } else {
                    ovt.push(self.docs.at(i).txt.clone());
                }
            }
            let mut rf = String::from_str(path);
            let mut rd = String::new();
            let mut ad = String::new();
            let r = self.owning_root(path);
            if r >= 0 {
                rf = self.roots.at(r as usize).root_file.clone();
                rd = self.roots.at(r as usize).root_dir.clone();
                ad = self.roots.at(r as usize).alt_dir.clone();
            } else {
                self.file_roots(path, &mut rd, &mut ad);
            }
            let mut diags = Vector::<analysis::DiagRec>::new();
            let pkg = analysis::compile(&rf, &rd, &ad, &self.std_dir, self.target, ovf, ovt, "", &mut diags);
            let mut parsed = false;
            for m in 0..pkg.modules.len() {
                let c = analysis::canon_path(&pkg.modules.at(m).file);
                let hit = c.as_str() == path;
                if hit {
                    parsed = pkg.modules.at(m).has_ast;
                    if parsed {
                        if member {
                            out = feat::complete_member(&pkg, m, off);
                        } else {
                            out = feat::complete_general(&pkg, m, off);
                        }
                    }
                    break;
                }
            }
            if parsed {
                return out;
            }
            variant += 1;
        }
        return out;
    }

    const fn sort_prefix(kind: i32) str<'static> {
        if kind == 6 {
            return "0";
        }
        if kind == 5 || kind == 2 || kind == 20 {
            return "1";
        }
        if kind == 3 {
            return "2";
        }
        if kind == 22 || kind == 13 || kind == 7 || kind == 8 || kind == 21 {
            return "3";
        }
        if kind == 9 {
            return "4";
        }
        if kind == 14 {
            return "9";
        }
        return "5";
    }

    fn completion_list(items: &Vector<feat::CompItem>) json::JSON {
        let first = feat::first_offers(items);
        let mut arr = json::JSON::array();
        for i in 0..items.len() {
            if !first[i] {
                continue;
            }
            let it = items.at(i);
            let mut o = json::JSON::object();
            o.emplace("label", json::JSON::str(&it.label));
            o.emplace("kind", json::JSON::integer(it.kind));
            if it.detail.len() != 0 {
                o.emplace("detail", json::JSON::str(&it.detail));
            }
            let mut st = String::from_str(Server::sort_prefix(it.kind));
            st.push_str(&it.label);
            o.emplace("sortText", json::JSON::string(st));
            arr.push_back(o);
        }
        let mut list = json::JSON::object();
        list.emplace("isIncomplete", json::JSON::Bool(false));
        list.emplace("items", arr);
        return list;
    }

    fn attr_arg_context(txt: str, off: u32) String {
        let mut i = off as usize;
        let mut depth = 0;
        while i > 0 {
            let b = txt[i - 1];
            if b == b'\n' {
                return String::new();
            }
            if b == b')' {
                depth += 1;
            } else if b == b'(' {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            i -= 1;
        }
        if i == 0 {
            return String::new();
        }
        let e = i - 1;
        let mut s = e;
        while s > 0 && (text::ident_byte(txt[s - 1]) || txt[s - 1] == b'.') {
            s -= 1;
        }
        if s == e || s == 0 || txt[s - 1] != b'@' {
            return String::new();
        }
        return String::from_str(txt.slice(s, e));
    }

    const fn is_ws_byte(b: u8) bool {
        return b == b' ' || b == b'\t' || b == b'\r' || b == b'\n';
    }

    const fn skip_ws_back(txt: str, pos: usize) usize {
        let mut i = pos;
        while i > 0 && Server::is_ws_byte(txt[i - 1]) {
            i -= 1;
        }
        return i;
    }

    const fn prev_word_start(txt: str, end: usize) usize {
        let mut s = end;
        while s > 0 && text::ident_byte(txt[s - 1]) {
            s -= 1;
        }
        return s;
    }

    const fn skip_angle_back(txt: str, pos: usize) usize {
        if pos == 0 || txt[pos - 1] != b'>' {
            return pos;
        }
        let mut i = pos - 1;
        let mut depth: i32 = 1;
        while i > 0 && depth > 0 {
            let b = txt[i - 1];
            if b == b'>' {
                depth += 1;
            } else if b == b'<' {
                depth -= 1;
            } else if b == b';' || b == b'{' || b == b'}' {
                return pos;
            }
            i -= 1;
        }
        if depth == 0 {
            return i;
        }
        return pos;
    }

    // Walks backward from `pos` (just before a `,` or inside a delimiter) to find the enclosing
    // unmatched `(`, `<`, `{`, or single `|`. Returns the index of that opener, or `txt.len()` if none.
    const fn find_enclosing_delim(txt: str, pos: usize) usize {
        let mut i = pos;
        let mut paren: i32 = 0;
        let mut bracket: i32 = 0;
        let mut brace: i32 = 0;
        let mut angle: i32 = 0;
        let mut steps: usize = 0;
        while i > 0 && steps < 4096 {
            let b = txt[i - 1];
            if b == b')' {
                paren += 1;
            } else if b == b'(' {
                if paren == 0 && bracket == 0 && brace == 0 && angle == 0 {
                    return i - 1;
                }
                if paren > 0 {
                    paren -= 1;
                }
            } else if b == b']' {
                bracket += 1;
            } else if b == b'[' {
                if bracket == 0 && paren == 0 && brace == 0 && angle == 0 {
                    return txt.len();
                }
                if bracket > 0 {
                    bracket -= 1;
                }
            } else if b == b'}' {
                brace += 1;
            } else if b == b'{' {
                if brace == 0 && paren == 0 && bracket == 0 && angle == 0 {
                    return i - 1;
                }
                if brace > 0 {
                    brace -= 1;
                }
            } else if b == b'>' {
                if i < 2 || txt[i - 2] != b'=' && txt[i - 2] != b'-' {
                    angle += 1;
                }
            } else if b == b'<' {
                if angle == 0 && paren == 0 && bracket == 0 && brace == 0 {
                    return i - 1;
                }
                if angle > 0 {
                    angle -= 1;
                }
            } else if b == b'|' {
                let dbl = i >= 2 && txt[i - 2] == b'|' || i < txt.len() && txt[i] == b'|';
                if !dbl && paren == 0 && bracket == 0 && brace == 0 && angle == 0 {
                    return i - 1;
                }
            } else if b == b';' && paren == 0 && bracket == 0 && brace == 0 && angle == 0 {
                return txt.len();
            }
            i -= 1;
            steps += 1;
        }
        return txt.len();
    }

    const fn is_closure_bar_start(txt: str, bar_pos: usize) bool {
        if bar_pos > 0 && txt[bar_pos - 1] == b'|' {
            return false;
        }
        if bar_pos + 1 < txt.len() && txt[bar_pos + 1] == b'|' {
            return false;
        }
        let p = Server::skip_ws_back(txt, bar_pos);
        if p == 0 {
            return true;
        }
        let b = txt[p - 1];
        if b == b'(' || b == b',' || b == b'=' || b == b'{' || b == b';' || b == b'[' {
            return true;
        }
        if b == b'>' && p >= 2 && txt[p - 2] == b'=' {
            return true;
        }
        if text::ident_byte(b) {
            let s = Server::prev_word_start(txt, p);
            let w = txt.slice(s, p);
            return w == "ensures" || w == "return" || w == "move" || w == "in";
        }
        return false;
    }

    const fn is_decl_brace_header(txt: str, brace_pos: usize) bool {
        let mut p = Server::skip_ws_back(txt, brace_pos);
        p = Server::skip_angle_back(txt, p);
        p = Server::skip_ws_back(txt, p);
        if p == 0 || !text::ident_byte(txt[p - 1]) {
            return false;
        }
        let s_nm = Server::prev_word_start(txt, p);
        let e_kw = Server::skip_ws_back(txt, s_nm);
        if e_kw == 0 || !text::ident_byte(txt[e_kw - 1]) {
            return false;
        }
        let s_kw = Server::prev_word_start(txt, e_kw);
        let kw = txt.slice(s_kw, e_kw);
        return kw == "struct" || kw == "union" || kw == "enum";
    }

    // Classifies whether `ws` (the start of the identifier being typed) sits in a declaration-name
    // slot where the user is inventing a new name:
    //   0 = normal completion context
    //   1 = pure declaration name (suppress all completions)
    //   2 = binding name or `mut` (`let`, `static`, excluding `if let` / `while let`)
    //   3 = constant name or `fn` (`const`, excluding `*const`)
    const fn decl_name_context(txt: str, ws: usize) i32 {
        if ws == 0 {
            return 0;
        }
        let has_ws = Server::is_ws_byte(txt[ws - 1]);
        let e1 = Server::skip_ws_back(txt, ws);
        if e1 == 0 {
            return 0;
        }
        let b1 = txt[e1 - 1];

        // 1. Preceded by a keyword (separated by whitespace).
        if has_ws && text::ident_byte(b1) {
            let s1 = Server::prev_word_start(txt, e1);
            if s1 > 0 && (txt[s1 - 1] == b'.' || txt[s1 - 1] == b':' || txt[s1 - 1] == b'@') {
                return 0;
            }
            let w1 = txt.slice(s1, e1);
            if w1 == "struct" || w1 == "enum" || w1 == "union" || w1 == "interface" || w1 == "type" || w1 == "fn" || w1 == "lemma" || w1 == "for" || w1 == "forall" || w1 == "exists" {
                return 1;
            }
            let e0 = Server::skip_ws_back(txt, s1);
            if w1 == "const" {
                if e0 > 0 && txt[e0 - 1] == b'*' {
                    return 0;
                }
                return 3;
            }
            if w1 == "static" {
                return 2;
            }
            if w1 == "let" {
                if e0 > 0 && text::ident_byte(txt[e0 - 1]) {
                    let s0 = Server::prev_word_start(txt, e0);
                    let w0 = txt.slice(s0, e0);
                    if w0 == "if" || w0 == "while" {
                        return 0;
                    }
                }
                return 2;
            }
            if w1 == "as" {
                let mut ls = s1;
                while ls > 0 && txt[ls - 1] != b'\n' {
                    ls -= 1;
                }
                let head = txt.slice(ls, s1).trim();
                if head.starts_with("import ") || head.starts_with("import\t") {
                    return 1;
                }
                return 0;
            }
            if w1 == "pub" {
                if e0 > 0 && (txt[e0 - 1] == b'{' || txt[e0 - 1] == b',') {
                    let open = if txt[e0 - 1] == b'{' {
                        e0 - 1
                    } else {
                        Server::find_enclosing_delim(txt, e0 - 1)
                    };
                    if open < txt.len() && txt[open] == b'{' && Server::is_decl_brace_header(txt, open) {
                        return 1;
                    }
                }
                return 0;
            }
            if w1 == "mut" {
                if e0 > 0 && (txt[e0 - 1] == b'(' || txt[e0 - 1] == b',') {
                    return 1;
                }
                if e0 > 0 && text::ident_byte(txt[e0 - 1]) {
                    let s0 = Server::prev_word_start(txt, e0);
                    let w0 = txt.slice(s0, e0);
                    if w0 == "static" {
                        return 1;
                    }
                    if w0 == "let" {
                        let ep = Server::skip_ws_back(txt, s0);
                        if ep > 0 && text::ident_byte(txt[ep - 1]) {
                            let sp = Server::prev_word_start(txt, ep);
                            let wp = txt.slice(sp, ep);
                            if wp == "if" || wp == "while" {
                                return 0;
                            }
                        }
                        return 1;
                    }
                }
                return 0;
            }
            return 0;
        }

        // 2. `pub(module)` / `pub(package)` before a struct/union field name.
        if has_ws && b1 == b')' {
            let open_p = Server::find_enclosing_delim(txt, e1 - 1);
            if open_p < txt.len() && txt[open_p] == b'(' {
                let ep = Server::skip_ws_back(txt, open_p);
                if ep > 0 && text::ident_byte(txt[ep - 1]) {
                    let sp = Server::prev_word_start(txt, ep);
                    if txt.slice(sp, ep) == "pub" {
                        let eb = Server::skip_ws_back(txt, sp);
                        if eb > 0 && (txt[eb - 1] == b'{' || txt[eb - 1] == b',') {
                            let open = if txt[eb - 1] == b'{' {
                                eb - 1
                            } else {
                                Server::find_enclosing_delim(txt, eb - 1)
                            };
                            if open < txt.len() && txt[open] == b'{' && Server::is_decl_brace_header(txt, open) {
                                return 1;
                            }
                        }
                    }
                }
            }
            return 0;
        }

        // 3. Delimiter-initiated declaration-name slots:
        //    fn/lemma params `(a, b)`, generic params `<T, U>`, struct/union/enum members `{ x, y }`,
        //    and closure/ensures binders `|a, b|`.
        if b1 == b'(' || b1 == b'<' || b1 == b'{' || b1 == b'|' || b1 == b',' {
            let open = if b1 == b',' {
                Server::find_enclosing_delim(txt, e1 - 1)
            } else {
                e1 - 1
            };
            if open >= txt.len() {
                return 0;
            }
            let ob = txt[open];
            if ob == b'(' {
                let mut p = Server::skip_ws_back(txt, open);
                p = Server::skip_angle_back(txt, p);
                p = Server::skip_ws_back(txt, p);
                if p == 0 || !text::ident_byte(txt[p - 1]) {
                    return 0;
                }
                let s_nm = Server::prev_word_start(txt, p);
                let e_kw = Server::skip_ws_back(txt, s_nm);
                if e_kw == 0 || !text::ident_byte(txt[e_kw - 1]) {
                    return 0;
                }
                let s_kw = Server::prev_word_start(txt, e_kw);
                let kw = txt.slice(s_kw, e_kw);
                if kw == "fn" || kw == "lemma" {
                    return 1;
                }
                return 0;
            }
            if ob == b'<' {
                let p = Server::skip_ws_back(txt, open);
                if p == 0 || !text::ident_byte(txt[p - 1]) {
                    return 0;
                }
                let s_nm = Server::prev_word_start(txt, p);
                let nm = txt.slice(s_nm, p);
                if nm == "extend" {
                    return 1;
                }
                let e_kw = Server::skip_ws_back(txt, s_nm);
                if e_kw == 0 || !text::ident_byte(txt[e_kw - 1]) {
                    return 0;
                }
                let s_kw = Server::prev_word_start(txt, e_kw);
                let kw = txt.slice(s_kw, e_kw);
                if kw == "struct" || kw == "enum" || kw == "union" || kw == "interface" || kw == "type" || kw == "fn" || kw == "lemma" {
                    return 1;
                }
                return 0;
            }
            if ob == b'{' {
                if Server::is_decl_brace_header(txt, open) {
                    return 1;
                }
                return 0;
            }
            if ob == b'|' {
                if Server::is_closure_bar_start(txt, open) {
                    return 1;
                }
                return 0;
            }
        }
        return 0;
    }

    fn import_path_prefix(line_head: str) (bool, str) {
        if line_head == "import" {
            return (true, "");
        }
        if !(line_head.starts_with("import ") || line_head.starts_with("import\t")) {
            return (false, "");
        }
        let rest = line_head.slice(6, line_head.len()).trim();
        if rest.len() == 0 {
            return (true, "");
        }
        if !rest.ends_with("::") {
            return (false, "");
        }
        for i in 0..rest.len() {
            let b = rest[i];
            if !text::ident_byte(b) && b != b':' {
                return (false, "");
            }
        }
        return (true, rest);
    }

    fn on_completion(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut moff: usize = 0;
        let mdi = self.manifest_hit(req, &mut moff);
        if mdi >= 0 {
            let mut arr = json::JSON::array();
            let items = btoml::completions(&self.docs.at(mdi as usize).txt, moff);
            for i in 0..items.len() {
                let mut it = json::JSON::object();
                it.emplace("label", json::JSON::str(&items.at(i).label));
                it.emplace("kind", json::JSON::integer(14));
                it.emplace("detail", json::JSON::str(&items.at(i).doc));
                arr.push_back(it);
            }
            let mut list = json::JSON::object();
            list.emplace("isIncomplete", json::JSON::Bool(false));
            list.emplace("items", arr);
            respond(f, req.at_key("id"), &list);
            return;
        }
        let uri = doc_uri(req);
        let mut line: i64 = 0;
        let mut ch: i64 = 0;
        if let Some(params) = req.value("params") {
            if let Some(pos) = params.value("position") {
                line = pos.value_i64("line", 0);
                ch = pos.value_i64("character", 0);
            }
        }
        let di = self.find_doc(uri);
        if di < 0 {
            let none = Vector::<feat::CompItem>::new();
            let list = Server::completion_list(&none);
            respond(f, req.at_key("id"), &list);
            return;
        }
        let txt = self.docs.at(di as usize).txt.as_str();
        let off = text::pos_to_offset_direct(txt, line as u32, ch as u32);
        let path = self.docs.at(di as usize).path.as_str();
        let mut ws = off as usize;
        while ws > 0 && text::ident_byte(txt[ws - 1]) {
            ws -= 1;
        }
        let prev = if ws > 0 {
            txt[ws - 1]
        } else {
            0u8
        };
        let mut attr_ws = ws;
        while attr_ws > 0 && (text::ident_byte(txt[attr_ws - 1]) || txt[attr_ws - 1] == b'.') {
            attr_ws -= 1;
        }
        let at_attr = attr_ws > 0 && txt[attr_ws - 1] == b'@';
        let mut ln_start = ws;
        while ln_start > 0 && txt[ln_start - 1] != b'\n' {
            ln_start -= 1;
        }
        let line_head = txt.slice(ln_start, ws).trim();
        let mut items = Vector::<feat::CompItem>::new();
        let r = self.owning_root(path);
        let mut m: i32 = -1;
        if r >= 0 {
            m = self.root_module(r as usize, path);
            if m >= 0 {
                analysis::ensure_bodies(&mut self.roots[r as usize].pkg, m as usize);
            }
        }
        let have_ast = m >= 0 && self.roots.at(r as usize).pkg.modules.at(m as usize).has_ast;
        let (is_imp, imp_pfx) = Server::import_path_prefix(line_head);
        if at_attr {
            items = feat::complete_attributes();
            if have_ast {
                feat::complete_custom_attributes(&self.roots.at(r as usize).pkg, m as usize, &mut items);
            }
        } else if prev == b'\'' {
            if have_ast {
                items = feat::complete_labels(&self.roots.at(r as usize).pkg, m as usize, off);
            }
        } else if is_imp {
            if r >= 0 {
                items = feat::complete_import_paths(&self.roots.at(r as usize).pkg, &self.std_dir, imp_pfx);
            }
        } else {
            let actx = Server::attr_arg_context(txt, ws as u32);
            if actx.as_str() == "platform" {
                items = feat::complete_platform_args();
            } else if actx.as_str() == "arch" {
                items = feat::complete_arch_args();
            } else if actx.as_str() == "attribute" {
                items = feat::complete_attribute_schema_args();
            } else if actx.as_str() == "derive" {
                if have_ast {
                    items = feat::complete_interfaces(&self.roots.at(r as usize).pkg, m as usize);
                }
            } else {
                let dot = ws > 0 && txt[ws - 1] == b'.' && !(ws > 1 && txt[ws - 2] == b'.');
                let path2 = ws > 1 && txt[ws - 1] == b':' && txt[ws - 2] == b':';
                let dctx = if dot || path2 {
                    0
                } else {
                    Server::decl_name_context(txt, ws)
                };
                if dctx == 1 {
                    // Naming a fresh declaration: withhold unrelated symbols and keywords.
                } else if dctx == 2 {
                    items.push(feat::CompItem { label: String::from_str("mut"), kind: 14, detail: String::new() });
                } else if dctx == 3 {
                    items.push(feat::CompItem { label: String::from_str("fn"), kind: 14, detail: String::new() });
                } else if dot || path2 {
                    if have_ast {
                        items = feat::complete_member(&self.roots.at(r as usize).pkg, m as usize, off);
                    }
                    if items.len() == 0 {
                        let path9 = String::from_str(path);
                        let txt9 = String::from_str(txt);
                        items = self.complete_via_probe(&path9, &txt9, off, true);
                    }
                } else if have_ast && feat::item_at(&self.roots.at(r as usize).pkg, m as usize, off) {
                    items = feat::complete_general(&self.roots.at(r as usize).pkg, m as usize, off);
                } else {
                    let path9 = String::from_str(path);
                    let txt9 = String::from_str(txt);
                    items = self.complete_via_probe(&path9, &txt9, off, false);
                    if items.len() == 0 && have_ast {
                        items = feat::complete_general(&self.roots.at(r as usize).pkg, m as usize, off);
                    } else if items.len() == 0 {
                        items = feat::complete_keywords();
                    }
                }
            }
        }
        let list = Server::completion_list(&items);
        respond(f, req.at_key("id"), &list);
    }

    fn fix_text_edit(d: &analysis::DiagRec, src: str, ls: &Vector<u32>) json::JSON {
        let mut te = json::JSON::object();
        if d.fix_kind == 1 || d.fix_kind == 2 {
            te.emplace("range", range_json(src, ls, d.fix_start, 0));
        } else {
            te.emplace("range", range_json(src, ls, d.fix_start, d.fix_end - d.fix_start));
        }
        if d.fix_kind == 1 {
            te.emplace("newText", json::JSON::str("_"));
        } else if d.fix_kind == 2 {
            te.emplace("newText", json::JSON::str("const "));
        } else if d.fix_kind == 4 {
            te.emplace("newText", json::JSON::str(&d.fix_text));
        } else {
            te.emplace("newText", json::JSON::str(""));
        }
        return te;
    }

    fn workspace_edit(self: &Self, r: usize, m: usize, edits: json::JSON) json::JSON {
        let uri = text::path_to_uri(self.roots.at(r).files.at(m).as_str());
        let mut changes = json::JSON::object();
        changes.emplace(&uri, edits);
        let mut we = json::JSON::object();
        we.emplace("changes", changes);
        return we;
    }

    fn fix_edit_json(self: &Self, r: usize, m: usize, k: usize, ls: &Vector<u32>) json::JSON {
        let src = self.roots.at(r).pkg.source_of(m);
        let mut edits = json::JSON::array();
        edits.push_back(Server::fix_text_edit(self.roots.at(r).diags.at(k), src, ls));
        return self.workspace_edit(r, m, edits);
    }

    fn fixall_edit_json(self: &Self, r: usize, m: usize, ls: &Vector<u32>) json::JSON {
        let src = self.roots.at(r).pkg.source_of(m);
        let diags = &self.roots.at(r).diags;
        let mut ks = Vector::<u32>::new();
        for k in 0..diags.len() {
            let d = diags.at(k);
            if d.module as usize == m && d.fix_kind >= 0 && d.fix_kind <= 4 {
                ks.push(k as u32);
            }
        }
        ks.sort_by(
            fn(x: &u32, y: &u32) i32 {
                let c = diags.at((*y) as usize).fix_start.cmp(&diags.at((*x) as usize).fix_start);
                if c != 0 {
                    return c;
                }
                return x.cmp(y);
            },
        );
        let mut edits = json::JSON::array();
        let mut low: i64 = -1;
        for i in 0..ks.len() {
            let d = diags.at((*ks.at(i)) as usize);
            let fe = astn::pick(d.fix_kind == 1 || d.fix_kind == 2, d.fix_start, d.fix_end);
            if low >= 0 && fe as i64 > low {
                continue;
            }
            edits.push_back(Server::fix_text_edit(d, src, ls));
            low = d.fix_start;
        }
        return self.workspace_edit(r, m, edits);
    }

    fn diag_echo(self: &Self, r: usize, m: usize, k: usize, ls: &Vector<u32>) json::JSON {
        let src = self.roots.at(r).pkg.source_of(m);
        let d = self.roots.at(r).diags.at(k);
        let dj = diag_json(range_json(src, ls, d.start, d.len), d.severity, d.code, "super-c", &d.msg);
        let mut dl = json::JSON::array();
        dl.push_back(dj);
        return dl;
    }

    const fn quoted_name(msg: str) str {
        let mut i: usize = 0;
        while i < msg.len() && msg[i] != b'\'' {
            i += 1;
        }
        if i >= msg.len() {
            return "";
        }
        let s = i + 1;
        let mut e = s;
        while e < msg.len() && msg[e] != b'\'' {
            e += 1;
        }
        if e >= msg.len() {
            return "";
        }
        return msg.slice(s, e);
    }

    // Handle `textDocument/codeAction`: synthesize quick-fixes from overlapping `DiagRec` fixes,
    // auto-import edits for unresolved identifiers, and missing interface method stubs within the range.
    fn on_code_action(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut arr = json::JSON::array();
        if !self.cap_action_literals {
            respond(f, req.at_key("id"), &arr);
            return;
        }
        let h = self.locate_range(req);
        if !h.ok {
            respond(f, req.at_key("id"), &arr);
            return;
        }
        let mut want_quickfix = true;
        let mut want_fixall = true;
        if let Some(params) = req.value("params") {
            if let Some(ctx) = params.value("context") {
                if let Some(only) = ctx.value("only") {
                    if only.is_array() {
                        want_quickfix = false;
                        want_fixall = false;
                        for i in 0..only.size() {
                            if !only.at(i).is_string() {
                                continue;
                            }
                            let kind = only.at(i).get_str();
                            if kind == "quickfix" || kind.len() == 0 {
                                want_quickfix = true;
                            }
                            if kind == "source" || kind == "source.fixAll" || kind.len() == 0 {
                                want_fixall = true;
                            }
                        }
                    }
                }
            }
        }
        let src = self.roots.at(h.r).pkg.source_of(h.m);
        let ls = text::line_starts(src);
        let uri = text::path_to_uri(self.roots.at(h.r).files.at(h.m).as_str());
        let diags = &self.roots.at(h.r).diags;
        let mut nfix: usize = 0;
        for k in 0..diags.len() {
            let d = diags.at(k);
            if d.module as usize != h.m {
                continue;
            }
            if d.fix_kind >= 0 && d.fix_kind <= 4 {
                nfix += 1;
            }
            let dend = d.start + d.len;
            if d.start > h.end || dend < h.off {
                continue;
            }
            if want_quickfix && d.fix_kind >= 0 && d.fix_kind <= 4 {
                let mut title = String::from_str("Remove unused code");
                if d.fix_kind == 1 {
                    title.clear();
                    title.push_str("Prefix with '_'");
                } else if d.fix_kind == 2 {
                    title.clear();
                    title.push_str("Declare 'const fn'");
                } else if d.fix_kind == 4 {
                    title.clear();
                    title.push_str("Apply fix");
                }
                let mut act = json::JSON::object();
                act.emplace("title", json::JSON::string(title));
                act.emplace("kind", json::JSON::str("quickfix"));
                act.emplace("diagnostics", self.diag_echo(h.r, h.m, k, &ls));
                if self.cap_action_resolve {
                    let mut data = json::JSON::object();
                    data.emplace("uri", json::JSON::str(&uri));
                    data.emplace("rev", json::JSON::integer(self.revision as i64));
                    data.emplace("diag", json::JSON::integer(k as i64));
                    act.emplace("data", data);
                } else {
                    act.emplace("edit", self.fix_edit_json(h.r, h.m, k, &ls));
                }
                arr.push_back(act);
            }
            if want_quickfix && d.severity == 1 {
                let nm = Server::quoted_name(&d.msg);
                if nm.len() != 0 && d.msg.as_str().starts_with("cannot find") {
                    let own_path = self.roots.at(h.r).pkg.modules.at(h.m).path.as_str();
                    let mut cands = feat::import_candidates(&self.roots.at(h.r).pkg, h.m, nm);
                    for r2 in 0..self.roots.len() {
                        if r2 == h.r || !self.roots.at(r2).built {
                            continue;
                        }
                        if self.roots.at(r2).pkg.modules.len() == 0 {
                            let ex = &self.roots.at(r2).exports;
                            for x in 0..ex.len() {
                                if ex.at(x).name.as_str() == nm && ex.at(x).path.as_str() != own_path && !cands.contains(
                                    &ex.at(x).path,
                                ) {
                                    cands.push(ex.at(x).path.clone());
                                }
                            }
                            continue;
                        }
                        let nmods = self.roots.at(r2).pkg.modules.len();
                        let extra = feat::import_candidates(&self.roots.at(r2).pkg, nmods, nm);
                        for x in 0..extra.len() {
                            if extra.at(x).as_str() == own_path {
                                continue;
                            }
                            if !cands.contains(extra.at(x)) {
                                cands.push(extra.at(x).clone());
                            }
                        }
                    }
                    let at = feat::import_insert_at(&self.roots.at(h.r).pkg, h.m);
                    for c in 0..cands.len() {
                        if c >= 3 {
                            break;
                        }
                        let mut ins = String::from_str("import ");
                        ins.push_str(cands.at(c).as_str());
                        ins.push_str(";\n");
                        let mut te = json::JSON::object();
                        te.emplace("range", range_json(src, &ls, at, 0));
                        te.emplace("newText", json::JSON::string(ins));
                        let mut edits = json::JSON::array();
                        edits.push_back(te);
                        let mut changes = json::JSON::object();
                        changes.emplace(&uri, edits);
                        let mut we = json::JSON::object();
                        we.emplace("changes", changes);
                        let mut title = String::from_str("Import ");
                        title.push_str(cands.at(c).as_str());
                        let mut act = json::JSON::object();
                        act.emplace("title", json::JSON::string(title));
                        act.emplace("kind", json::JSON::str("quickfix"));
                        act.emplace("diagnostics", self.diag_echo(h.r, h.m, k, &ls));
                        act.emplace("edit", we);
                        arr.push_back(act);
                    }
                }
                if nm.len() != 0 && d.msg.as_str().starts_with("missing method") {
                    if let Some(stub) = feat::iface_stub(&self.roots.at(h.r).pkg, h.m, d.start, nm) {
                        let mut te = json::JSON::object();
                        te.emplace("range", range_json(src, &ls, stub.at, 0));
                        te.emplace("newText", json::JSON::str(&stub.text));
                        let mut edits = json::JSON::array();
                        edits.push_back(te);
                        let mut changes = json::JSON::object();
                        changes.emplace(&uri, edits);
                        let mut we = json::JSON::object();
                        we.emplace("changes", changes);
                        let mut title = String::from_str("Implement '");
                        title.push_str(nm);
                        title.push_str("'");
                        let mut act = json::JSON::object();
                        act.emplace("title", json::JSON::string(title));
                        act.emplace("kind", json::JSON::str("quickfix"));
                        act.emplace("diagnostics", self.diag_echo(h.r, h.m, k, &ls));
                        act.emplace("edit", we);
                        arr.push_back(act);
                    }
                }
            }
        }
        if want_fixall && nfix != 0 {
            let mut act = json::JSON::object();
            act.emplace("title", json::JSON::str("Fix all Super-C quick fixes in this file"));
            act.emplace("kind", json::JSON::str("source.fixAll"));
            if self.cap_action_resolve {
                let mut data = json::JSON::object();
                data.emplace("uri", json::JSON::str(&uri));
                data.emplace("rev", json::JSON::integer(self.revision as i64));
                data.emplace("fixall", json::JSON::Bool(true));
                act.emplace("data", data);
            } else {
                act.emplace("edit", self.fixall_edit_json(h.r, h.m, &ls));
            }
            arr.push_back(act);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_code_action_resolve(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let po = req.value("params");
        if po.is_none() {
            send_error(f, req.at_key("id"), -32602, "missing code action");
            return;
        }
        let action = po.unwrap();
        let da = action.value("data");
        if da.is_none() {
            respond(f, req.at_key("id"), action);
            return;
        }
        let data = da.unwrap();
        let uri = data.value_str("uri");
        let rev = data.value_i64("rev", -1);
        if rev != self.revision as i64 {
            send_error(f, req.at_key("id"), -32803, "the document changed; request code actions again");
            return;
        }
        let h = self.doc_hit(uri);
        if !h.ok {
            send_error(f, req.at_key("id"), -32803, "the document is no longer part of a built package");
            return;
        }
        let r = h.r;
        let m = h.m;
        let mut out = action.clone();
        let ls = text::line_starts(self.roots.at(r).pkg.source_of(m));
        let fixall = data.value("fixall").is_some();
        if fixall {
            out.emplace("edit", self.fixall_edit_json(r, m, &ls));
            respond(f, req.at_key("id"), &out);
            return;
        }
        let k = data.value_i64("diag", -1);
        let diags = &self.roots.at(r).diags;
        if k < 0 || k as usize >= diags.len() || diags.at(k as usize).fix_kind < 0 {
            send_error(f, req.at_key("id"), -32803, "the diagnostic is gone; request code actions again");
            return;
        }
        out.emplace("edit", self.fix_edit_json(r, m, k as usize, &ls));
        respond(f, req.at_key("id"), &out);
    }

    fn on_watched_files(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut any_work = false;
        let mut need_full = false;
        let mut need_rescan = false;
        let mut df_own = Vector::<String>::new();
        let mut dt_own = Vector::<String>::new();
        if let Some(params) = req.value("params") {
            if let Some(chs) = params.value("changes") {
                if chs.is_array() {
                    for i in 0..chs.size() {
                        let ch = chs.at(i);
                        let u = ch.value_str("uri");
                        if u.len() == 0 {
                            continue;
                        }
                        let kind = ch.value_i64("type", 2);
                        let p = uri_doc_path(u);
                        if is_manifest_path(&p) {
                            self.reload_manifest_for(&p);
                            any_work = true;
                            need_full = true;
                            need_rescan = true;
                        } else if p.as_str().ends_with(".spc") {
                            if kind == 1 || kind == 3 {
                                any_work = true;
                                need_rescan = true;
                                for r in 0..self.roots.len() {
                                    if self.root_module(r, &p) >= 0 {
                                        self.roots[r].built = false;
                                        need_full = need_full || !self.is_batch(r);
                                    }
                                }
                                continue;
                            }
                            let mut open_matches = false;
                            for d in 0..self.docs.len() {
                                if self.docs.at(d).path.as_str() == p.as_str() {
                                    if let Some(disk) = loader::read_file(&p) {
                                        if disk.as_str() == self.docs.at(d).txt.as_str() {
                                            open_matches = true;
                                        }
                                    }
                                    break;
                                }
                            }
                            if open_matches {
                                continue;
                            }
                            any_work = true;
                            let mut in_manifest = false;
                            for r in 0..self.roots.len() {
                                if !self.is_batch(r) && self.root_module(r, &p) >= 0 {
                                    in_manifest = true;
                                } else if self.is_batch(r) && self.root_module(r, &p) >= 0 {
                                    self.roots[r].built = false;
                                }
                            }
                            if in_manifest {
                                switch loader::read_file(&p) {
                                    Some(disk) => {
                                        df_own.push(p);
                                        dt_own.push(disk);
                                    },
                                    None => {
                                        for r in 0..self.roots.len() {
                                            if !self.is_batch(r) && self.root_module(r, &p) >= 0 {
                                                self.roots[r].built = false;
                                            }
                                        }
                                        need_full = true;
                                    },
                                }
                            }
                        }
                    }
                }
            }
        }
        if !any_work {
            return;
        }
        let mut df = Vector::<str>::new();
        let mut dt = Vector::<str>::new();
        for i in 0..df_own.len() {
            df.push(&df_own[i]);
            dt.push(&dt_own[i]);
        }
        self.rebuild_all_with_disk(f, !need_full, need_rescan, &df, &dt);
    }

    fn reload_manifest_for(self: &mut Self, manifest_path: str) {
        let folder = String::from_str(loader::dirname_of(manifest_path));
        if !self.folders.contains(&folder) && self.folder_of(manifest_path).len() != 0 {
            for r in 0..self.roots.len() {
                let rd = self.roots.at(r).root_dir.as_str();
                if self.is_batch(r) && rd.starts_with(&folder) && (rd.len() == folder.len() || rd[folder.len()] == b'/') {
                    self.roots[r].built = false;
                }
            }
            return;
        }
        let mp = Server::abs_under(&folder, "build.toml");
        let mano = bman::load(&mp, false);
        if mano.is_none() {
            return;
        }
        let man = mano.unwrap();
        let rf = Server::abs_under(&folder, &man.root);
        let mut found = false;
        for r in 0..self.roots.len() {
            if self.roots.at(r).origin.len() == 0 && !self.roots.at(r).sweep && self.roots.at(r).ws.as_str() == folder.as_str() {
                found = true;
                if self.roots.at(r).root_file.as_str() != rf.as_str() {
                    self.roots[r].root_file = rf.clone();
                    self.roots[r].root_dir = String::from_str(loader::dirname_of(&rf));
                }
                self.roots[r].built = false;
            }
        }
        if !found {
            let primary = folder.as_str() == self.ws_root.as_str();
            self.add_folder_root(&folder, primary);
        }
        self.set_out_skip(&folder, &man.out_dir);
    }

    fn on_folders_changed(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        if let Some(params) = req.value("params") {
            if let Some(ev) = params.value("event") {
                if let Some(ad) = ev.value("added") {
                    if ad.is_array() {
                        for i in 0..ad.size() {
                            let u = ad.at(i).value_str("uri");
                            if u.len() != 0 {
                                let p = text::uri_to_path(u);
                                let c = analysis::canon_path(&p);
                                if !self.folders.contains(&c) {
                                    let cf = c.clone();
                                    self.folders.push(c);
                                    let _ = self.add_manifest_root(&cf, -1);
                                }
                            }
                        }
                    }
                }
                if let Some(rm) = ev.value("removed") {
                    if rm.is_array() {
                        for i in 0..rm.size() {
                            let u = rm.at(i).value_str("uri");
                            if u.len() == 0 {
                                continue;
                            }
                            let p = text::uri_to_path(u);
                            let c = analysis::canon_path(&p);
                            let cs = c.as_str();
                            self.folders.retain(|x: &String| x.as_str() != cs);
                            self.roots.retain(|x: &Root| x.ws.as_str() != cs);
                        }
                    }
                }
            }
        }
        if self.folders.len() != 0 {
            self.ws_root = self.folders.at(0).clone();
        }
        self.rebuild_all(f, false, true);
    }

    fn on_implementation(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let locs = feat::implementations(&self.roots.at(h.r).pkg, h.m, h.off);
        let mut arr = json::JSON::array();
        let mut lm = LsMemo::new();
        for i in 0..locs.len() {
            arr.push_back(self.loc_json(h.r, locs.at(i), &mut lm));
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_document_highlight(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let locs = feat::document_highlights(&self.roots.at(h.r).pkg, h.m, h.off);
        let src = self.roots.at(h.r).pkg.source_of(h.m);
        let ls = text::line_starts(src);
        let mut arr = json::JSON::array();
        for i in 0..locs.len() {
            let l = locs.at(i);
            let mut o = json::JSON::object();
            o.emplace("range", range_json(src, &ls, l.start, l.end - l.start));
            o.emplace("kind", json::JSON::integer(1));
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_signature_help(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        switch feat::signature_help(&self.roots.at(h.r).pkg, h.m, h.off) {
            Some(si) => {
                let mut params = json::JSON::array();
                for i in 0..si.params.len() {
                    let mut po = json::JSON::object();
                    po.emplace("label", json::JSON::str(si.params.at(i).as_str()));
                    params.push_back(po);
                }
                let mut sig = json::JSON::object();
                sig.emplace("label", json::JSON::str(&si.label));
                sig.emplace("parameters", params);
                let mut sigs = json::JSON::array();
                sigs.push_back(sig);
                let mut res = json::JSON::object();
                res.emplace("signatures", sigs);
                res.emplace("activeSignature", json::JSON::integer(0));
                res.emplace("activeParameter", json::JSON::integer(si.active));
                respond(f, req.at_key("id"), &res);
            },
            None => {
                respond_null(f, req);
            },
        }
    }

    fn on_document_symbol(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let uri = doc_uri(req);
        let h = self.doc_hit(uri);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let r = h.r;
        let m = h.m;
        let pkg = &self.roots.at(r).pkg;
        let syms = feat::document_symbols(pkg, m, true);
        let src = pkg.source_of(m);
        let ls = text::line_starts(src);
        if self.cap_hier_symbols {
            let mut arr = json::JSON::array();
            for i in 0..syms.len() {
                if syms.at(i).parent >= 0 {
                    continue;
                }
                let mut o = doc_sym_json(syms.at(i), src, &ls, true);
                let mut kids = json::JSON::array();
                for k in 0..syms.len() {
                    if syms.at(k).parent == i as i32 {
                        kids.push_back(doc_sym_json(syms.at(k), src, &ls, false));
                    }
                }
                o.emplace("children", kids);
                arr.push_back(o);
            }
            respond(f, req.at_key("id"), &arr);
            return;
        }
        let mut arr = json::JSON::array();
        for i in 0..syms.len() {
            let s = syms.at(i);
            let mut loc = json::JSON::object();
            loc.emplace("uri", json::JSON::str(uri));
            loc.emplace("range", range_json(src, &ls, s.sel_start, s.sel_end - s.sel_start));
            let mut o = json::JSON::object();
            o.emplace("name", json::JSON::str(&s.name));
            o.emplace("kind", json::JSON::integer(s.kind));
            o.emplace("location", loc);
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_workspace_symbol(self: &Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut query = "";
        if let Some(params) = req.value("params") {
            query = params.value_str("query");
        }
        let mut keyed = Vector::<KeyedSym>::new();
        for r in 0..self.roots.len() {
            if !self.roots.at(r).built {
                continue;
            }
            let files = &self.roots.at(r).files;
            if self.roots.at(r).pkg.modules.len() == 0 {
                let syms = &self.roots.at(r).ws_syms;
                let mut added: usize = 0;
                for i in 0..syms.len() {
                    if added >= self.max_results {
                        break;
                    }
                    let cs = syms.at(i);
                    if cs.module as usize >= files.len() || !feat::fuzzy_has(&cs.name, query) {
                        continue;
                    }
                    keyed.push(
                        KeyedSym {
                            path: files.at(cs.module as usize).clone(),
                            r: r as u32,
                            sym: feat::WsSym {
                                name: cs.name.clone(),
                                kind: cs.kind,
                                module: cs.module,
                                start: cs.start,
                                end: cs.start,
                            },
                            cached: true,
                            sl: cs.sl,
                            sc: cs.sc,
                            el: cs.el,
                            ec: cs.ec,
                        },
                    );
                    added += 1;
                }
                continue;
            }
            let mut searched = Vector::<bool>::new();
            searched.reserve(files.len());
            for m in 0..files.len() {
                searched.push(self.in_workspace(files.at(m).as_str()));
            }
            let mut hits = Vector::<feat::WsSym>::new();
            feat::workspace_symbols(&self.roots.at(r).pkg, query, self.max_results, &searched, &mut hits);
            hits.reverse();
            loop {
                switch hits.pop() {
                    Some(h) => {
                        keyed.push(
                            KeyedSym {
                                path: files.at(h.module as usize).clone(),
                                r: r as u32,
                                sym: h,
                                cached: false,
                                sl: 0,
                                sc: 0,
                                el: 0,
                                ec: 0,
                            },
                        );
                    },
                    _ => {
                        break;
                    },
                }
            }
        }
        keyed.sort_by(|x: &KeyedSym, y: &KeyedSym| keyed_sym_cmp(x, y));
        let mut arr = json::JSON::array();
        let mut ls = LsMemo::new();
        for i in 0..keyed.len() {
            if arr.size() >= self.max_results {
                break;
            }
            if i > 0 && keyed_sym_cmp(keyed.at(i - 1), keyed.at(i)) == 0 {
                continue;
            }
            let ks = keyed.at(i);
            let mut o = json::JSON::object();
            o.emplace("name", json::JSON::str(&ks.sym.name));
            o.emplace("kind", json::JSON::integer(ks.sym.kind));
            if ks.cached {
                let mut loc = json::JSON::object();
                loc.emplace("uri", json::JSON::string(text::path_to_uri(&ks.path)));
                loc.emplace("range", range_json_pos(ks.sl, ks.sc, ks.el, ks.ec));
                o.emplace("location", loc);
            } else {
                let l = feat::Loc { module: ks.sym.module, start: ks.sym.start, end: ks.sym.end };
                o.emplace("location", self.loc_json(ks.r as usize, &l, &mut ls));
            }
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_folding_range(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let uri = doc_uri(req);
        let h = self.doc_hit(uri);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let r = h.r;
        let m = h.m;
        let pkg = &self.roots.at(r).pkg;
        let locs = feat::folding_ranges(pkg, m);
        let src = pkg.source_of(m);
        let ls = text::line_starts(src);
        let mut arr = json::JSON::array();
        for i in 0..locs.len() {
            let l = locs.at(i);
            let s = text::offset_to_pos(src, &ls, l.start);
            let e = text::offset_to_pos(src, &ls, l.end);
            if e.line <= s.line {
                continue;
            }
            let mut o = json::JSON::object();
            o.emplace("startLine", json::JSON::integer(s.line));
            o.emplace("endLine", json::JSON::integer(e.line));
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_selection_range(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let po = req.value("params");
        if po.is_none() {
            respond_null(f, req);
            return;
        }
        let params = po.unwrap();
        let pso = params.value("positions");
        let h = self.doc_hit(doc_uri(req));
        if !h.ok || pso.is_none() || !pso.unwrap().is_array() {
            respond_null(f, req);
            return;
        }
        let positions = pso.unwrap();
        let r = h.r;
        let m = h.m;
        let pkg = &self.roots.at(r).pkg;
        let src = pkg.source_of(m);
        let ls = text::line_starts(src);
        let mut arr = json::JSON::array();
        for pi in 0..positions.size() {
            let pv = positions.at(pi);
            let off = text::pos_to_offset(src, &ls, pv.value_i64("line", 0) as u32, pv.value_i64("character", 0) as u32);
            let chain = feat::selection_ranges(pkg, m, off);
            let mut cur = json::JSON::default();
            let mut i = chain.len();
            while i > 0 {
                i -= 1;
                let l = chain.at(i);
                let mut o = json::JSON::object();
                o.emplace("range", range_json(src, &ls, l.start, l.end - l.start));
                if !cur.is_null() {
                    o.emplace("parent", replace(&mut cur, json::JSON::default()));
                }
                cur = o;
            }
            if cur.is_null() {
                let mut o = json::JSON::object();
                o.emplace("range", range_json(src, &ls, off, 0));
                cur = o;
            }
            arr.push_back(cur);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_inlay_hint(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate_range(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let pkg = &self.roots.at(h.r).pkg;
        let hints = feat::inlay_hints(pkg, h.m, h.off, h.end);
        let src = pkg.source_of(h.m);
        let ls = text::line_starts(src);
        let mut arr = json::JSON::array();
        for i in 0..hints.len() {
            let hh = hints.at(i);
            let pos = text::offset_to_pos(src, &ls, hh.off);
            let mut po = json::JSON::object();
            po.emplace("line", json::JSON::integer(pos.line));
            po.emplace("character", json::JSON::integer(pos.character));
            let mut o = json::JSON::object();
            o.emplace("position", po);
            o.emplace("label", json::JSON::str(&hh.label));
            o.emplace("kind", json::JSON::integer(1));
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn current_diags_for(self: &Self, uri: str) json::JSON {
        let di = self.find_doc(uri);
        let path = if di >= 0 {
            self.docs.at(di as usize).path.clone()
        } else {
            uri_doc_path(uri)
        };
        let mut ps = PubSet { uris: Vector::<String>::new(), arrs: Vector::<json::JSON>::new() };
        for r in 0..self.roots.len() {
            if self.roots.at(r).built {
                self.publish_root_diags(r, &mut ps, &path);
            }
        }
        if is_manifest_path(&path) {
            self.publish_manifest_diags(&mut ps);
        } else if is_lir_path(&path) {
            self.publish_lir_diags(&mut ps);
        }
        let want = text::path_to_uri(&path);
        for i in 0..ps.uris.len() {
            if ps.uris.at(i).as_str() == want.as_str() || ps.uris.at(i).as_str() == uri {
                return replace(ps.arrs.index_mut(i), json::JSON::default());
            }
        }
        return json::JSON::array();
    }

    fn on_pull_diagnostic(self: &Self, req: &json::JSON, f: *mut stdio::FILE) {
        let uri = doc_uri(req);
        let mut prev = "";
        if let Some(params) = req.value("params") {
            prev = params.value_str("previousResultId");
        }
        if uri.len() == 0 {
            send_error(f, req.at_key("id"), -32602, "textDocument.uri is required");
            return;
        }
        let arr = self.current_diags_for(uri);
        let dumped = arr.dump();
        let mut rid = String::from_str("d");
        rid.push_u64(hash(&dumped));
        if prev.len() != 0 && prev == rid.as_str() {
            let mut raw = String::with_capacity(rid.len() + 48);
            raw.push_str("{\"kind\":\"unchanged\",\"resultId\":\"");
            raw.push_str(&rid);
            raw.push_str("\"}");
            respond_raw(f, req.at_key("id"), &raw);
            return;
        }
        let mut raw = String::with_capacity(dumped.len() + rid.len() + 48);
        raw.push_str("{\"kind\":\"full\",\"resultId\":\"");
        raw.push_str(&rid);
        raw.push_str("\",\"items\":");
        raw.push_str(&dumped);
        raw.push_byte(b'}');
        respond_raw(f, req.at_key("id"), &raw);
    }

    fn hier_item(self: &Self, r: usize, d: astn::DefId, kind: i64) json::JSON {
        let pkg = &self.roots.at(r).pkg;
        let a = pkg.module_ast_const(d.module);
        let nm = feat::decl_name(a, d.node);
        let full = a.at_const(d.node).span;
        let nsp = if nm != astn::NODE_NONE {
            a.at_const(nm).span
        } else {
            full
        };
        let src = pkg.source_of(d.module as usize);
        let ls = text::line_starts(src);
        let mut o = json::JSON::object();
        o.emplace("name", json::JSON::str(src.slice(nsp.start as usize, nsp.end as usize)));
        o.emplace("kind", json::JSON::integer(kind));
        let uri = text::path_to_uri(self.roots.at(r).files.at(d.module as usize).as_str());
        o.emplace("uri", json::JSON::str(&uri));
        o.emplace("range", range_json(src, &ls, full.start, full.end - full.start));
        o.emplace("selectionRange", range_json(src, &ls, nsp.start, nsp.end - nsp.start));
        let mut data = json::JSON::object();
        data.emplace("uri", json::JSON::string(uri));
        data.emplace("off", json::JSON::integer(nsp.start));
        o.emplace("data", data);
        return o;
    }

    fn hier_locate(self: &mut Self, req: &json::JSON) Hit {
        let miss = Hit {};
        let po = req.value("params");
        if po.is_none() {
            return miss;
        }
        let io = po.unwrap().value("item");
        if io.is_none() {
            return miss;
        }
        let da = io.unwrap().value("data");
        if da.is_none() {
            return miss;
        }
        let uri = da.unwrap().value_str("uri");
        let off = da.unwrap().value_i64("off", -1);
        if uri.len() == 0 || off < 0 {
            return miss;
        }
        let mut h = self.doc_hit(uri);
        h.off = off as u32;
        h.end = off as u32;
        return h;
    }

    fn on_prepare_call_hierarchy(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let h = self.locate(req);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let pkg = &self.roots.at(h.r).pkg;
        let mut d = feat::def_at(pkg, h.m, h.off);
        let named_fn = d.node != astn::NODE_NONE && pkg.module_ast_const(d.module).at_const(d.node).kind == astn::NodeKind::NODE_FUNCTION;
        if !named_fn {
            let fnid = feat::enclosing_function(pkg, h.m, h.off);
            if fnid == astn::NODE_NONE {
                respond_null(f, req);
                return;
            }
            d = astn::DefId { module: h.m as astn::ModuleId, node: fnid };
        }
        let mut arr = json::JSON::array();
        arr.push_back(self.hier_item(h.r, d, 12));
        respond(f, req.at_key("id"), &arr);
    }

    fn resolve_def(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE, hier: bool, h: &mut Hit, d: &mut astn::DefId) bool {
        *h = if hier {
            self.hier_locate(req)
        } else {
            self.locate(req)
        };
        if !h.ok {
            respond_null(f, req);
            return false;
        }
        *d = feat::def_at(&self.roots.at(h.r).pkg, h.m, h.off);
        if d.node == astn::NODE_NONE {
            respond_null(f, req);
            return false;
        }
        return true;
    }

    fn on_incoming_calls(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut h = Hit { ok: false, r: 0, m: 0, off: 0, end: 0 };
        let mut d = astn::DefId { module: 0, node: astn::NODE_NONE };
        if !self.resolve_def(req, f, true, &mut h, &mut d) {
            return;
        }
        let mut hits = Vector::<RefHit>::new();
        self.collect_refs(h.r, d, false, &mut hits);
        let mut froms = Vector::<RefHit>::new();
        let mut ranges = Vector::<json::JSON>::new();
        let mut lm = LsMemo::new();
        let mut fns = Vector::<feat::FnSpan>::new();
        for i in 0..hits.len() {
            let rh = *hits.at(i);
            let src = self.roots.at(rh.r as usize).pkg.source_of(rh.m as usize);
            if lm.r != rh.r as usize || lm.m != rh.m {
                fns = feat::body_functions(&self.roots.at(rh.r as usize).pkg, rh.m as usize);
                lm.update(rh.r as usize, rh.m, src);
            }
            let fnid = feat::enclosing_in(&fns, rh.s);
            if fnid == astn::NODE_NONE {
                continue;
            }
            let rj = range_json(src, &lm.ls, rh.s, rh.e - rh.s);
            let mut gi: i64 = -1;
            for k in 0..froms.len() {
                if froms.at(k).r == rh.r && froms.at(k).m == rh.m && froms.at(k).s == fnid {
                    gi = k as i64;
                }
            }
            if gi < 0 {
                froms.push(RefHit { r: rh.r, m: rh.m, s: fnid, e: 0 });
                ranges.push(json::JSON::array());
                gi = froms.len() as i64 - 1;
            }
            ranges[gi as usize].push_back(rj);
        }
        let mut arr = json::JSON::array();
        for k in 0..froms.len() {
            let g = *froms.at(k);
            let fd = astn::DefId { module: g.m as astn::ModuleId, node: g.s };
            let mut o = json::JSON::object();
            o.emplace("from", self.hier_item(g.r as usize, fd, 12));
            o.emplace("fromRanges", replace(ranges.index_mut(k), json::JSON::default()));
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_outgoing_calls(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut h = Hit { ok: false, r: 0, m: 0, off: 0, end: 0 };
        let mut d = astn::DefId { module: 0, node: astn::NODE_NONE };
        if !self.resolve_def(req, f, true, &mut h, &mut d) {
            return;
        }
        analysis::ensure_bodies(&mut self.roots[h.r].pkg, d.module as usize);
        let pkg = &self.roots.at(h.r).pkg;
        let calls = feat::calls_in(pkg, d.module as usize, d.node);
        let src = pkg.source_of(d.module as usize);
        let ls = text::line_starts(src);
        let mut tos = Vector::<astn::DefId>::new();
        let mut ranges = Vector::<json::JSON>::new();
        for i in 0..calls.len() {
            let c = calls.at(i);
            let mut gi: i64 = -1;
            for k in 0..tos.len() {
                if tos.at(k).module == c.callee.module && tos.at(k).node == c.callee.node {
                    gi = k as i64;
                }
            }
            if gi < 0 {
                tos.push(c.callee);
                ranges.push(json::JSON::array());
                gi = tos.len() as i64 - 1;
            }
            ranges[gi as usize].push_back(range_json(src, &ls, c.start, c.end - c.start));
        }
        let mut arr = json::JSON::array();
        for k in 0..tos.len() {
            let mut o = json::JSON::object();
            o.emplace("to", self.hier_item(h.r, *tos.at(k), 12));
            o.emplace("fromRanges", replace(ranges.index_mut(k), json::JSON::default()));
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }

    fn on_prepare_type_hierarchy(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut h = Hit { ok: false, r: 0, m: 0, off: 0, end: 0 };
        let mut d = astn::DefId { module: 0, node: astn::NODE_NONE };
        if !self.resolve_def(req, f, false, &mut h, &mut d) {
            return;
        }
        let k = self.roots.at(h.r).pkg.module_ast_const(d.module).at_const(d.node).kind;
        let kind = type_sym_kind(k);
        if kind == 0 {
            respond_null(f, req);
            return;
        }
        let mut arr = json::JSON::array();
        arr.push_back(self.hier_item(h.r, d, kind));
        respond(f, req.at_key("id"), &arr);
    }

    fn on_type_hierarchy_related(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE, up: bool) {
        let mut h = Hit { ok: false, r: 0, m: 0, off: 0, end: 0 };
        let mut d = astn::DefId { module: 0, node: astn::NODE_NONE };
        if !self.resolve_def(req, f, true, &mut h, &mut d) {
            return;
        }
        let pkg = &self.roots.at(h.r).pkg;
        let locs = feat::extend_relations(pkg, d, up);
        let mut arr = json::JSON::array();
        for i in 0..locs.len() {
            let l = locs.at(i);
            let rd = feat::def_at(pkg, l.module as usize, l.start);
            if rd.node == astn::NODE_NONE {
                continue;
            }
            let k = pkg.module_ast_const(rd.module).at_const(rd.node).kind;
            let mut kind = type_sym_kind(k);
            if kind == 0 {
                kind = 23;
            }
            arr.push_back(self.hier_item(h.r, rd, kind));
        }
        respond(f, req.at_key("id"), &arr);
    }
}

const fn type_sym_kind(k: astn::NodeKind) i64 {
    return switch k {
        astn::NodeKind::NODE_STRUCT => 23,
        astn::NodeKind::NODE_ENUM => 10,
        astn::NodeKind::NODE_INTERFACE => 11,
        _ => 0,
    };
}

fn doc_sym_json(s: &feat::Sym, src: str, ls: &Vector<u32>, with_detail: bool) json::JSON {
    let mut o = json::JSON::object();
    o.emplace("name", json::JSON::str(&s.name));
    if with_detail && s.detail.len() != 0 {
        o.emplace("detail", json::JSON::str(&s.detail));
    }
    o.emplace("kind", json::JSON::integer(s.kind));
    o.emplace("range", range_json(src, ls, s.start, s.end - s.start));
    o.emplace("selectionRange", range_json(src, ls, s.sel_start, s.sel_end - s.sel_start));
    return o;
}
