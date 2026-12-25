// `super-c lsp`: a Language Server Protocol server over stdio. Single-threaded and synchronous.
// Document edits update built roots incrementally (analysis::recompile re-analyzes only the edit's
// import-closure reach); every open/close/config change and any edit outside that domain falls back
// to the full codegen-free recompile. SC_LSP_NO_INCR=1 forces the full path everywhere (parity mode);
// SC_LSP_BUDGET_MB bounds retained packages (closed-file roots evict first, open docs pin theirs).
// After every message that left borrow checks owed, the borrow round runs (`borrowck_round`) and
// publishes again; an edit that arrives meanwhile abandons it. Every path stays absolute: the
// process keeps the working directory the client started it in.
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
import ast::ast as astn;
import utils::diag_codes as dc;

/// An open editor document (the overlay source of truth while open).
pub(package) struct Doc {
    pub(package) uri: String,
    pub(package) path: String, // canonical (realpath'd when possible) filesystem path
    pub(package) txt: String,
    pub(package) version: i64,
}

/// One cached workspace symbol retained after a root's package is evicted: name, LSP kind, module
/// index into `Root.files`, byte start for deduplication, and precomputed LSP line/character range.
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

/// One compiled unit: the manifest root (build.toml's entry), a per-file root for an open doc outside
/// the manifest closure, or a workspace-batch chunk (sweep=true, origin ""): bounded shared packages
/// for closed .spc files outside the manifest closure. Batch packages evict immediately after
/// extracting diagnostics and workspace symbols, keeping resident memory flat.
pub(package) struct Root {
    pub(package) ws: String, // canonical workspace folder that owns this root ("" for a per-file root)
    pub(package) root_file: String,
    pub(package) root_dir: String,
    pub(package) alt_dir: String,
    pub(package) origin: String, // "" for the manifest/batch roots; the file path that spawned a per-file root
    pub(package) sweep: bool, // workspace-batch chunk: built cooperatively on large repos, evicted when done
    pub(package) chunk: u32, // chunk index within a (ws, root_dir, alt_dir) batch group
    pub(package) members: Vector<String>, // batch only: the swept files (relative paths) it lints
    pub(package) pkg: loader::Package,
    pub(package) files: Vector<String>, // canonical module file paths, index-aligned with pkg.modules
    pub(package) file_order: Vector<u32>, // indices into `files`, sorted by path for O(log N) lookup
    pub(package) diags: Vector<analysis::DiagRec>, // last build's records (codeAction reads the fixes)
    pub(package) pos: Vector<u32>, // after eviction: each diag's LSP range as 4 values (start line/char, end line/char)
    pub(package) ws_syms: Vector<CachedSym>, // after eviction: workspace/symbol entries
    pub(package) exports: Vector<feat::ExportSym>, // after eviction: public module exports for missing-import codeAction
    pub(package) built: bool,
    pub(package) compacted: bool, // finished batch root has compacted/evicted its package
    pub(package) last_used: u64, // server tick of the last build or input touching this root (LRU eviction order)
}

// The probe texts `Server::probe_text` makes.
const PROBE_VARIANTS: i32 = 3;

/// Whole-process server state: open documents, built roots, negotiated client capabilities and the
/// per-URI semantic-token history that delta requests diff against.
pub(package) struct Server {
    pub(package) docs: Vector<Doc>,
    pub(package) roots: Vector<Root>, // roots[0] is the primary folder's manifest root when has_manifest
    pub(package) has_manifest: bool,
    pub(package) std_dir: String,
    pub(package) target: i32,
    pub(package) published: Vector<String>, // URIs whose last publish was non-empty (for clearing)
    pub(package) ws_root: String, // canonical primary workspace folder ("" before initialize)
    pub(package) folders: Vector<String>, // every canonical workspace folder (ws_root first)
    pub(package) out_folders: Vector<String>, // canonical folder per out_skips entry
    pub(package) out_skips: Vector<String>, // that folder's manifest out-dir name (its sweep skips it)
    pub(package) swept: Vector<SweptDir>, // the last directory walk of each swept folder
    pub(package) canceled_tick: Vector<u64>, // sv.tick when each canceled id arrived (staleness purge)
    pub(package) last_req_tick: u64, // tick of the most recently handled request
    pub(package) shutdown_seen: bool,
    pub(package) initialized: bool, // initialize accepted exactly once
    pub(package) revision: u64, // bumps on every workspace input transaction (open/change/close/disk/config)
    pub(package) canceled: Vector<String>, // dumped ids of $/cancelRequest notifications not yet consumed
    // Messages read ahead of the loop (while folding rapid edits or polling during the borrow
    // round), in arrival order, at most QUEUE_MAX, with each message's kind (Q_*).
    pub(package) queue: Vector<String>,
    pub(package) queue_kind: Vector<u8>,
    pub(package) input_end: bool, // a read ahead met the end of the input (or a framing error): the loop ends
    pub(package) bc_unpublished: bool, // a stopped borrow round changed records no publish carried yet
    // Negotiated client capabilities, read once at initialize.
    pub(package) cap_hier_symbols: bool, // hierarchical documentSymbol trees
    pub(package) cap_doc_changes: bool, // versioned documentChanges workspace edits
    pub(package) cap_pull_diags: bool, // textDocument/diagnostic pull requests
    pub(package) cap_delta_tokens: bool, // semanticTokens/full/delta requests
    pub(package) cap_action_literals: bool, // CodeAction literals (without it, codeAction returns nothing)
    pub(package) cap_action_resolve: bool, // lazy codeAction/resolve for the `edit` property
    pub(package) cap_watch_dynreg: bool, // dynamic didChangeWatchedFiles registration
    pub(package) parent_pid: i64, // initialize.processId (0 = none); polled between messages
    pub(package) max_results: usize, // per-request result cap (initializationOptions.maxResults)
    pub(package) budget_mb: i64, // retained-package budget (initializationOptions.budgetMb; 0 = use SC_LSP_BUDGET_MB)
    pub(package) tick: u64, // request counter driving least-recently-used eviction order
    pub(package) tok_uris: Vector<String>, // per-URI semantic-token state for delta requests: URI ...
    pub(package) tok_ids: Vector<u64>, // ... the resultId of the last full response ...
    pub(package) tok_data: Vector<Vector<u32>>, // ... and its encoded token data
    pub(package) tok_next: u64, // monotonically increasing semantic-token resultId source
}

/// One .spc file a directory walk found: its path as walked (under the folder), its canonical form,
/// and the import roots `super-c lint` of the workspace analyzes it with (`Server::walk_dir`).
pub(package) struct SweptFile {
    pub(package) path: String,
    pub(package) canon: String,
    pub(package) root_dir: String,
    pub(package) alt_dir: String,
}

/// A workspace folder's .spc files from its last directory walk, sorted by `path` (byte order).
pub(package) struct SweptDir {
    pub(package) folder: String,
    pub(package) files: Vector<SweptFile>,
}

// Directory levels a workspace walk descends below its folder. Links are never followed, so only
// a real directory cycle (a bind mount) could recurse further.
const SWEEP_MAX_DEPTH: u32 = 64;

// Maximum swept files per workspace-batch chunk (bounds transient batch peak memory), and maximum
// unbuilt swept files processed synchronously inside `rebuild_all` before deferring remaining chunks
// to the interruptible background round.
const BATCH_CHUNK_MAX: usize = 100;
const SYNC_SWEEP_MAX: usize = 32;

// Messages the server reads ahead of the loop (`Server.queue`), and the didChange notifications
// one analysis round folds.
const QUEUE_MAX: usize = 256;
const FOLD_MAX: usize = 65536;

// The kind of a queued message (`Server.queue_kind`): a didChange notification (it folds into an
// analysis round and stops the borrow round at once), a request or open/close notification (it stops
// the borrow round between modules and interrupts background batch sweeps immediately), or anything
// else (it waits for the round).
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

// Loader stop callback for cooperative workspace-batch compilation: yields immediately on any
// incoming request, edit, open, or close.
fn batch_poll_stop(ctx: *mut void) bool {
    return bc_stop(ctx, true);
}

const fn never_bc_stop(_ctx: *mut void, _between: bool) bool {
    return false;
}

// The borrow round's stop poll (`analysis::borrowck_pending`): the messages that arrived since the
// round began are read into the queue. A queued didChange stops the round at the next item, so a
// superseded buffer's borrow records are never published; a queued request stops it at the next
// module (`between`), so the request waits for one module's check at most.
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

// JSON-RPC plumbing.

fn respond(f: *mut stdio::FILE, id: &json::JSON, result: &json::JSON) {
    let mut body = String::with_capacity(256);
    body.push_str("{\"jsonrpc\":\"2.0\",\"id\":");
    id.dump_into(&mut body);
    body.push_str(",\"result\":");
    result.dump_into(&mut body);
    body.push_byte(b'}');
    transport::write_message(f, &body);
}

// As `respond`, with the result as pre-rendered JSON text (for static payloads like the capabilities).
fn respond_raw(f: *mut stdio::FILE, id: &json::JSON, result: str) {
    let mut body = String::with_capacity(result.len() + 40);
    body.push_str("{\"jsonrpc\":\"2.0\",\"id\":");
    id.dump_into(&mut body);
    body.push_str(",\"result\":");
    body.push_str(result);
    body.push_byte(b'}');
    transport::write_message(f, &body);
}

// An LSP Diagnostic object.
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
        // Inactive code (the only hint): the client fades it (DiagnosticTag.Unnecessary).
        let mut tags = json::JSON::array();
        tags.push_back(json::JSON::integer(1));
        dj.emplace("tags", tags);
    }
    return dj;
}

// Answer request `req` with a null result.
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

// Server-to-client request registering the **/*.spc and **/build.toml watchers dynamically. The
// client's response is consumed (not dispatched) by the main loop.
fn register_watchers(f: *mut stdio::FILE) {
    transport::write_message(
        f,
        M"({"jsonrpc":"2.0","id":"sc-reg-watch","method":"client/registerCapability","params":{"registrations":[{"id":"sc-watch","method":"workspace/didChangeWatchedFiles","registerOptions":{"watchers":[{"globPattern":"**/*.spc"},{"globPattern":"**/build.toml"}]}}]}})",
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

// Diagnostics: rebuild every root and republish.

fn range_json(src: str, ls: &Vector<u32>, start: u32, len: u32) json::JSON {
    let s = text::offset_to_pos(src, ls, start);
    let e = text::offset_to_pos(src, ls, start + len);
    return range_json_pos(s.line, s.character, e.line, e.character);
}

// An LSP range from positions already converted (line and UTF-16 character of both ends).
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

// The line starts of one (root, module) source, recomputed only when the module changes: a
// response that emits many ranges walks each source once, not once per range.
struct LsMemo {
    pub(package) r: usize,
    pub(package) m: u32,
    pub(package) ls: Vector<u32>,
}

extend LsMemo {
    fn new() LsMemo {
        return LsMemo { r: lex::USIZE_MAX, m: 0xFFFFFFFF, ls: Vector::<u32>::new() };
    }

    // Make `ls` the line starts of module `m` of root `r`, whose source is `src`.
    fn update(self: &mut Self, r: usize, m: u32, src: str) {
        if self.r != r || self.m != m {
            self.ls = text::line_starts(src);
            self.r = r;
            self.m = m;
        }
    }
}

// Per-URI accumulator for one publish round.
struct PubSet {
    pub(package) uris: Vector<String>,
    pub(package) arrs: Vector<json::JSON>,
}

extend PubSet {
    // Register a URI with its complete list (possibly empty), replacing anything gathered for it.
    fn push_all(self: &mut Self, uri: String, arr: json::JSON) {
        let i = self.slot(uri);
        self.arrs.set(i, arr);
    }

    // The index of `uri`'s list, registering an empty one first when the URI is new.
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

// Lifecycle + document sync handlers.

/// The server's advertised capability set. UTF-16 positions are advertised explicitly; the optional
/// providers (pull diagnostics, token deltas, lazy code-action resolve) are advertised only when the
/// CLIENT declared support for them at initialize; response shapes that depend on client capabilities
/// (hierarchical symbols, versioned document edits) are negotiated and applied per response.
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

// A doc's canonical path from its URI (realpath when the file exists on disk).
fn uri_doc_path(uri: str) String {
    let raw = text::uri_to_path(uri);
    return analysis::canon_path(&raw);
}

// The `params.textDocument.uri` of a request; empty when absent.
const fn doc_uri(req: &json::JSON) str {
    if let Some(params) = req.value("params") {
        if let Some(td) = params.value("textDocument") {
            return td.value_str("uri");
        }
    }
    return "";
}

// `build.toml` is served by the manifest half of the server (src/lsp/buildtoml.spc): it is not Super-C
// source, so none of the package machinery applies to it.
const fn is_manifest_path(path: str) bool {
    return path.ends_with("build.toml");
}

// Positional requests: hover / definition / references / rename.

// A positional request resolved onto a built package: root r, module m, byte span [off, end]
// (end == off for point requests).
struct Hit {
    pub(package) ok: bool,
    pub(package) r: usize,
    pub(package) m: usize,
    pub(package) off: u32,
    pub(package) end: u32,
}

// A reference site keyed by its canonical file path, the primary key of the deterministic result order.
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

// A workspace symbol hit keyed by its canonical file path (`r` is the root that found it).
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

// One cross-root reference site: root, module (within that root's package), byte span.
struct RefHit {
    pub(package) r: u32,
    pub(package) m: u32,
    pub(package) s: u32,
    pub(package) e: u32,
}

// Main loop.

// A request id is valid when it is a string or a number (LSP integer). Booleans, arrays, objects
// and null are not request ids.
const fn valid_id(id: &json::JSON) bool {
    return id.is_string() || id.is_number();
}

/// The blocking stdio server loop; returns the process exit code: 0 for a clean shutdown-then-exit,
/// 1 on EOF (client vanished) or an `exit` without a prior `shutdown`.
pub(package) fn run(std_dir: str, target: i32) i32 {
    // Load errors reach the client as diagnostics (`analysis::load_diags`), not stderr.
    let mut log = String::new();
    loader::set_load_log(&mut log);
    let code = serve(std_dir, target, &mut log);
    loader::set_load_log(null);
    return code;
}

// `run`'s loop, with the load log it empties per message.
fn serve(std_dir: str, target: i32, log: &mut String) i32 {
    let mut sv = Server { std_dir: String::from_str(std_dir), target: target, max_results: 5000 };
    let fin = stdio::stdin();
    let fout = stdio::stdout();
    let mut rd = transport::Reader::new(fin);
    loop {
        log.truncate(0);
        let msgo = if sv.queue.len() != 0 {
            let _ = sv.queue_kind.remove(0);
            sv.queue.remove(0)
        } else if sv.input_end {
            Option::<String>::None
        } else {
            transport::read_message(&mut rd)
        };
        if msgo.is_none() {
            // EOF: the client vanished without exit.
            return 1;
        }
        let msg = msgo.unwrap();
        let mut req = json::JSON::default();
        let mut bad = true;
        switch json::parse(&msg) {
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
            continue;
        }
        // Structural validation: jsonrpc must be "2.0", method a string, an id (when present) a
        // string or number. A malformed request errors; a malformed notification is dropped.
        let is_req = req.contains_key("id");
        if is_req && !valid_id(req.at_key("id")) {
            let nullid = json::JSON::default();
            send_error(fout, &nullid, -32600, "invalid request id");
            continue;
        }
        let jr_ok = req.value_str("jsonrpc") == "2.0";
        let mo = req.value("method");
        let m_ok = mo.is_some() && mo.unwrap().is_string();
        // A message with an id and a result/error but no method is the client's response to a
        // server-to-client request (dynamic registration): consume it silently.
        if jr_ok && !m_ok && is_req && (req.contains_key("result") || req.contains_key("error")) {
            continue;
        }
        if !jr_ok || !m_ok {
            if is_req {
                send_error(fout, req.at_key("id"), -32600, "invalid request");
            }
            continue;
        }
        sv.tick += 1;
        // Parent-death detection: after the client's process dies, the next message (or EOF) ends the server.
        // A pid the system cannot ask about (WASI, an error) counts as alive.
        if sv.parent_pid > 0 && !process::is_alive(sv.parent_pid as u32).unwrap_or(true) {
            return 1;
        }
        let method = req.value_str("method");
        // Lifecycle gates (LSP 3.17): before initialize only `initialize` and `exit` proceed;
        // requests get -32002, other notifications are dropped. After shutdown only `exit`.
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
            continue;
        }
        if sv.shutdown_seen && method != "shutdown" {
            if is_req {
                send_error(fout, req.at_key("id"), -32600, "server is shutting down");
            }
            continue;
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
            continue;
        }
        // A request whose id was already canceled gets the RequestCancelled response and no work.
        // Dispatch is synchronous, so a cancel recorded before the last handled request can only
        // target a completed request: purge it, or a client that reuses ids loses a live request.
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
                continue;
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
                // Dynamic watched-file registration first, so a client without static watcher support
                // starts delivering **/*.spc and **/build.toml changes.
                if sv.cap_watch_dynreg {
                    register_watchers(fout);
                }
                // First full round: the manifest build and workspace sweep publish diagnostics for the
                // whole build.toml folder before any document opens.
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
                sv.on_did_change(&req, fout, &mut rd);
            },
            "textDocument/didSave" => {}, // Overlays are already current.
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
        // Remaining unknown notifications ($/setTrace, ...) are ignored.
        if sv.initialized && !sv.shutdown_seen {
            sv.borrowck_round(fout, &mut rd);
            sv.clear_src_caches();
        }
    }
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

    // Module id of `path` inside root `r`, -1 when it is not part of that package.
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

    // A workspace-batch root (sweep=true: one per folder and import roots; its origin is "").
    const fn is_batch(self: &Self, r: usize) bool {
        return self.roots.at(r).sweep;
    }

    // First BUILT root containing `path` (manifest root first; the workspace batches LAST, so an open
    // doc's per-file root, built from the live overlay, wins over the batch's disk-built copy),
    // -1 if none. A budget-evicted root (files kept for diag republishing, package dropped) owns
    // nothing: its module table is empty, so feature queries must not land on it.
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

    // True when `path` is already known to the server: owned by a resident root, recorded in an
    // evicted batch root's file table, or present in the last workspace directory walk (`swept`).
    const fn is_known_file(self: &Self, path: str) bool {
        if self.owning_root(path) >= 0 {
            return true;
        }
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

    // Every open doc must belong to some root; docs outside every built package get a per-file root
    // (the import roots the workspace walk gives the file, `file_roots`).
    // Batch ownership does not count: its copy is disk-built, so an open doc needs its own root.
    // `rescan` walks the workspace folders again; otherwise the batch reuses the last walk.
    fn ensure_roots(self: &mut Self, rescan: bool) {
        for i in 0..self.docs.len() {
            let path = self.docs.at(i).path.as_str();
            // Only Super-C source compiles. An open build.toml is served by the manifest half of the
            // server; a package root for it makes the parser read TOML as Super-C and report a
            // parse error on its first line.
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

    // The workspace folder that contains `path` ("" when none does).
    const fn folder_of(self: &Self, path: str) str {
        for i in 0..self.folders.len() {
            let fo = self.folders.at(i).as_str();
            if path.len() > fo.len() + 1 && path.starts_with(fo) && path[fo.len()] == b'/' {
                return fo;
            }
        }
        return "";
    }

    // The import roots of `path` (`roots_of`, as the workspace walk gives them): its project is the
    // nearest directory between the file and its workspace folder that holds a build.toml (a
    // nested project builds with its own roots), else the folder. A file outside every folder
    // resolves its imports beside itself.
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
        // Each step drops one path component and stops at the folder; `sub` is the directory the
        // step left, so at the end the top directory under the project that holds the file.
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

    // The import roots (`rd`, `ad`) the workspace lint gives file `path` in directory `dir` of the
    // project at `proj` (`lint_project` in the driver's main): in a project with a `src/` (`alt`),
    // the project and its `src/` when the file's imports resolve there, else the file's own
    // directory (a standalone program); in a project without one, the project for a file at its
    // top and the top directory `sub` under it that holds any other.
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

    // Directory `dir` holds a build.toml file.
    fn has_manifest_file(dir: str) bool {
        let man = Server::abs_under(dir, "build.toml");
        return fs::stat(&man).map(|m: fs::Metadata| m.kind != fs::FileKind::Dir).unwrap_or(false);
    }

    // The workspace sweep: every .spc under the build.toml folder that no other package owns joins
    // the batch root of its import roots, one shared package per roots (the `super-c lint` recipe)
    // instead of a resident package per file. Hidden entries and the manifest out-dirs are skipped. A
    // batch rebuilds only when its member set changes (a file appears/vanishes, a doc opens into a
    // per-file root or closes back); otherwise its cached diagnostics republish. `rescan` repeats the
    // directory walks; a document edit cannot change the files on disk, so its rounds filter the
    // last walk again.
    fn ensure_sweep_roots(self: &mut Self, rescan: bool) {
        if rescan {
            self.swept.clear();
        }
        if !self.has_manifest && self.folders.len() == 0 {
            return;
        }
        for fi in 0..self.folders.len() {
            // The primary folder sweeps only under a manifest; extra folders always sweep so their
            // files get diagnostics.
            if fi == 0 && !self.has_manifest {
                continue;
            }
            let folder = self.folders.at(fi).clone();
            self.ensure_folder_sweep(&folder);
        }
    }

    // The index in `swept` of `folder`'s last walk, walking it first when there is none.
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

    // One or more bounded batch chunks per workspace folder and import roots: every .spc under the
    // folder not owned by a manifest root joins the batch of its import roots, split into chunks of
    // One batch root per distinct `(root_dir, alt_dir)` import group. Open
    // per-file roots do NOT alter batch membership (`owning_root` and `publish_slot` already give
    // open per-file roots precedence), so opening or closing a test file never invalidates batches.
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
        // Split very large import-root groups into bounded chunks of at most BATCH_CHUNK_MAX files
        // so loading hundreds of standalone test files never spikes peak memory on top of the
        // manifest root, while keeping chunk count small (1-3 chunks) so shared `src/` imports are
        // not re-compiled excessively.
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

    // Append every .spc file of the project at `proj` (`depth` levels below its workspace folder: the
    // folder itself, or a directory with its own build.toml) to `out`, with its out-dir `osk`
    // skipped. Import roots are resolved lazily in `ensure_folder_sweep` for non-manifest files only.
    fn walk_project(proj: str, depth: u32, osk: str, out: &mut Vector<SweptFile>) {
        Server::walk_dir(proj, proj, depth, osk, out);
    }

    // Append every .spc file under `dir` (`depth` levels below its workspace folder) of the project
    // at `proj` to `out`. A directory with its own build.toml is a nested project: its own out-dir
    // skipped. Links to directories are never followed (a link can point back up the tree); a link
    // to a .spc file counts as that file. Hidden entries and, in the project itself, the out-dir
    // `osk` are skipped.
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
            // A real directory descends; a link to one (a POSIX symlink, a Windows link or junction) never does.
            let lk = fs::lstat(&p);
            if lk.is_err() {
                continue;
            }
            let kind = lk.unwrap().kind;
            let real_dir = kind == fs::FileKind::Dir;
            if real_dir && Server::has_manifest_file(&p) {
                // The out-dir of a manifest that does not load is the default one.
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

    // Drop per-file roots whose doc closed and batch roots without a member (their diagnostics
    // clear via the published-set diff).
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

    // Rebuild `r` from the current overlays, converting its DiagRecs into per-URI publish entries.
    // `incr` allows the incremental path (document edits, closes, and watched-file updates): a built
    // root updates in place, and only the edit's reach re-analyzes; anything outside the incremental
    // domain falls back to the full compile below. SC_LSP_NO_INCR=1 disables the path entirely.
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
            // The incremental round borrows the documents; only the full compile below owns copies.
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
        // Drop the previous build BEFORE compiling: holding both packages doubled the peak.
        self.roots[r].pkg = loader::Package::new();
        if self.is_batch(r) && self.roots.at(r).members.len() == 0 {
            // A batch that lost its last member analyzes nothing; the next round drops it.
            self.roots[r].files = Vector::<String>::new();
            self.roots[r].file_order = Vector::<u32>::new();
            self.roots[r].diags = diags;
            self.roots[r].pos = Vector::<u32>::new();
            self.roots[r].ws_syms = Vector::<CachedSym>::new();
            self.roots[r].exports = Vector::<feat::ExportSym>::new();
            self.roots[r].built = true;
            return;
        }
        // A manifest root lints every workspace file it owns (incl. an in-repo std/); other roots
        // lint only their own root file, so each file's lint warnings come from exactly one root.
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

    // Install a freshly compiled `pkg` and `diags` into root `r`, building its sorted file map.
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

    // Where module `m` of root `r` publishes: its slot in `ps`, or -1 when it publishes elsewhere
    // or is filtered out (`only` != "" keeps just the module whose canonical file is `only`).
    // `owners` are the built manifest roots other than `r`.
    fn publish_slot(self: &Self, r: usize, m: usize, owners: &Vector<usize>, ps: &mut PubSet, only: str) i64 {
        let file = self.roots.at(r).files.at(m).as_str();
        if only.len() != 0 && file != only {
            return -1;
        }
        // Files a manifest package owns publish from it alone: a per-file/sweep root's closure
        // reaches std and friends, and republishing its (possibly stale) copies would duplicate them.
        for i in 0..owners.len() {
            if self.root_module(*owners.at(i), file) >= 0 {
                return -1;
            }
        }
        // A batch module whose file has a per-file root (its doc is open) publishes from that root's
        // overlay-fresh build, not the batch's disk-built copy, also in the round that builds that root
        // after the batch.
        if self.is_batch(r) {
            for q in 0..self.roots.len() {
                if q != r && self.roots.at(q).origin.as_str() == file {
                    return -1;
                }
            }
        }
        return ps.slot(text::path_to_uri(file)) as i64;
    }

    // Convert root `r`'s retained diagnostics into per-URI publish entries (module ids are
    // per-package). Also republishes a cached sweep root without rebuilding it, and a root whose
    // package the budget evicted from the positions saved at eviction. `only` as in `publish_slot`.
    fn publish_root_diags(self: &Self, r: usize, ps: &mut PubSet, only: str) {
        let root = self.roots.at(r);
        let evicted = root.pkg.modules.len() == 0;
        if evicted && root.pos.len() != root.diags.len() * 4 {
            // No package and no saved positions: nothing was analyzed.
            return;
        }
        // Single-file pull fast path: skip roots that do not even contain `only`.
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
        // Per module: -2 not decided yet, else the `publish_slot` verdict.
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
            let dj = diag_json(range, d.severity, d.code, "super-c", &d.msg);
            ps.arrs[sl as usize].push_back(dj);
        }
        if evicted {
            return;
        }
        // The code the build settings remove from each open document: a hint the client fades.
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

    // The LSP positions of root `r`'s diagnostics (4 values each, see `Root.pos`), computed from its
    // package before a budget eviction drops the sources.
    fn diag_positions(self: &Self, r: usize) Vector<u32> {
        let root = self.roots.at(r);
        let mut pos = Vector::<u32>::new();
        pos.reserve(root.diags.len() * 4);
        let mut lm = LsMemo::new();
        for k in 0..root.diags.len() {
            let d = root.diags.at(k);
            if d.module as usize >= root.pkg.modules.len() {
                // Never published (see `publish_root_diags`); the slot keeps the layout.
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

    // Extract workspace/symbol entries of root `r` before dropping its package on eviction. For a
    // batch root, only its own member files (not shared manifest modules already indexed by their
    // manifest root) are cached.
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

    // Cache diagnostics' LSP ranges, workspace symbols, and public exports of root `r`, then drop its package.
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

    // The version of the open document the round analyzed (the round is synchronous, so its
    // current version): a client drops a publication older than its buffer. A publication names
    // either a canonical module path or an open manifest's own URI, so the document matches on its
    // URI or its canonical path (no realpath needed).
    fn tag_version(self: &Self, params: &mut json::JSON, uri: str) {
        let path = text::uri_to_path(uri);
        for i in 0..self.docs.len() {
            if self.docs.at(i).uri.as_str() == uri || self.docs.at(i).path.as_str() == path.as_str() {
                params.emplace("version", json::JSON::integer(self.docs.at(i).version));
                return;
            }
        }
    }

    // Every OPEN build.toml gets the build's own verdict on it. An open manifest with no diagnostics
    // still registers its URI, so an earlier reported problem is cleared once fixed.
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

    // Rebuild everything and republish: every URI with diagnostics gets its list, every URI published
    // last round but clean now gets an explicit empty list. `rescan` walks the workspace folders again
    // (see `ensure_sweep_roots`).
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
        // Manifest roots build first: they decide which docs need per-file roots. Such a build is
        // this round's build of that root: the loop below republishes it instead of compiling twice.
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
        // Small workspaces (<= SYNC_SWEEP_MAX unbuilt swept files) build and evict batch chunks
        // synchronously here; large repos defer unbuilt batch chunks to the interruptible background
        // round (`borrowck_round`) so the manifest root publishes and answers queries immediately.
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

    // Publish the roots' records gathered in `ps` and every open manifest's: every URI with
    // diagnostics gets its list, every URI published last time but clean now an empty list.
    fn publish_set(self: &mut Self, f: *mut stdio::FILE, ps: &mut PubSet) {
        self.bc_unpublished = false;
        self.publish_manifest_diags(ps);
        for i in 0..ps.uris.len() {
            let mut params = json::JSON::object();
            params.emplace("uri", json::JSON::str(ps.uris.at(i).as_str()));
            self.tag_version(&mut params, ps.uris.at(i).as_str());
            params.emplace("diagnostics", replace(ps.arrs.index_mut(i), json::JSON::default()));
            notify(f, "textDocument/publishDiagnostics", &params);
        }
        // Clear URIs that had diagnostics last round and none now (sorted: a binary search each).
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

    // Publish every built root's records (the open manifests' too), as an analysis round does.
    fn republish(self: &mut Self, f: *mut stdio::FILE) {
        let mut ps = PubSet { uris: Vector::<String>::new(), arrs: Vector::<json::JSON>::new() };
        for r in 0..self.roots.len() {
            if self.roots.at(r).built {
                self.publish_root_diags(r, &mut ps, "");
            }
        }
        self.publish_set(f, &mut ps);
    }

    // The borrow round: every built root runs the borrow checks its analyses owe, then the roots'
    // records publish again when any changed. A didChange that arrives meanwhile stops the round
    // before it publishes (`bc_stop`); the next analysis round publishes what stands, and the
    // round after it runs the rest. A request that arrives meanwhile stops the round between two
    // checks once one finished; the loop serves it and the next round resumes, so a request waits
    // for one module's check at most, and every round that no edit stops finishes a check.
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
                if self.is_batch(r) && self.roots.at(r).pkg.modules.len() != 0 {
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
                // A root that finished a check counts as the round's progress: a waiting request is
                // served before the next root's first check.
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
                    // The checks that finished stand; the round that finishes publishes them, or the
                    // analysis round of the edit that stopped this one.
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
        // Publish finished manifest/open-doc borrow records before starting any background batch sweep.
        self.bc_unpublished = self.bc_unpublished || changed;
        if self.bc_unpublished && !bc_stop(sp, false) {
            self.republish(f);
            changed = false;
        }
        // Cooperative background sweep for deferred workspace-batch chunks: builds one bounded chunk
        // at a time, yields immediately to any incoming request/edit/open/close, and evicts each
        // chunk's package as soon as its diagnostics and workspace symbols are cached.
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
                // Interrupted by an incoming message: leave unbuilt and yield immediately.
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
        if self.bc_unpublished && !bc_stop(sp, false) {
            self.republish(f);
        }
    }

    // Retention budget (SC_LSP_BUDGET_MB; unset = unlimited): when the retained packages exceed it,
    // evict the ones no open document pins: the workspace batch and per-file roots of closed docs;
    // in LEAST-RECENTLY-USED order (each build stamps its root with the server tick; a closed root's
    // stamp freezes, so the longest-idle package goes first). Their diagnostics (and file maps) stay
    // for cached republishing; the next request that needs the package rebuilds it. Roots owning open
    // docs (the manifest included) are pinned.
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
            // The least-recently-used evictable root with a resident package.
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
                // Everything left is pinned.
                break;
            }
            let b = self.roots.at(pick as usize).pkg.retained_bytes();
            self.evict_root(pick as usize);
            total -= b;
        }
    }

    // Join `rel` under `base` unless it is already absolute.
    fn abs_under(base: str, rel: str) String {
        if rel.len() != 0 && (rel[0] == b'/' || rel.len() > 2 && rel[1] == b':') {
            return String::from_str(rel);
        }
        let mut out = String::from_str(base);
        out.push_byte(b'/');
        out.push_str(rel);
        return out;
    }

    // Add the manifest root of `folder`, first when `primary`; a primary folder's manifest makes the
    // server a manifest server.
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

    // Load `folder`/build.toml and append its manifest root (at `at` when >= 0, else at the end).
    // Returns true when a manifest was found. No process chdir: every path stays absolute.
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
            // Parent process: polled between messages so a dead client ends the server.
            self.parent_pid = params.value_i64("processId", 0);
            // Server settings (the plan's limit knobs live here, not in env vars alone).
            if let Some(io) = params.value("initializationOptions") {
                let mr = io.value_i64("maxResults", 0);
                if mr > 0 {
                    self.max_results = mr as usize;
                }
                self.budget_mb = io.value_i64("budgetMb", 0);
            }
            // Negotiated client capabilities that change response SHAPES or gate providers.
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
        // One manifest root per folder that carries a build.toml; the primary folder's sits first.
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
                // A malformed notification is dropped.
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
            // Only rescan the filesystem if the opened file is not already known to any root or walk.
            self.rebuild_all(f, true, !known);
        }
    }

    // One ranged change applied to `txt` in place. False = invalid range (negative positions, a
    // start past the end, or an end past the document): the whole notification is then dropped.
    fn apply_change(txt: &mut String, ch: &json::JSON) bool {
        let ro = ch.value("range");
        if ro.is_none() {
            // No range: a full-document replacement.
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

    // Incremental synchronization: changes apply IN ORDER, each ranged against the buffer state
    // left by the one before it (LSP change-event semantics). A change without a range replaces the
    // whole document, so full-sync clients keep working unchanged. Any invalid range drops the whole
    // notification (the malformed-notification rule) and keeps the previous buffer and version.
    // True when the notification changed a buffer.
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

    // One analysis round per burst of edits: while the next message has already arrived and is
    // another didChange, it folds into this round, so a superseded buffer is never analyzed and
    // its diagnostics never publish. Any other waiting message goes back to the loop unread.
    fn on_did_change(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE, rd: &mut transport::Reader) {
        if !self.apply_did_change(req) {
            return;
        }
        // The queued messages come first: they arrived before anything still unread.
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
        // An edit changes no file on disk: the sweep reuses its last directory walk.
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
            // If this closed doc had its own per-file root, dropping it is sufficient (no manifest
            // rebuild and no batch invalidation).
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
            // Closed doc inside a manifest root: compare buffer against disk. Unmodified/saved
            // buffers just release bodies incrementally; unsaved buffers revert that module
            // incrementally via `rebuild_all_with_disk`.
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

    // Release transient proof caches on roots that have no open documents left and decommit freed
    // allocator slabs back to the OS.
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

    // Map a request's (uri, position) onto (root, module, byte offset). Fails cleanly when the doc is
    // unknown or not part of any built package (callers respond null). A request on a document
    // the client never opened lands on a module whose bodies an analysis round released: they
    // come back for the request.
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

    // As `locate`, for requests carrying a `range` instead of a `position` (codeAction).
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

    // The built root and module that hold the document `uri`, with its bodies loaded (the client may
    // never have opened it, so they may be released); `ok` is false when there is none.
    fn doc_hit(self: &mut Self, uri: str) Hit {
        if uri.len() == 0 {
            return Hit {};
        }
        // Check open documents first to avoid a `realpath` syscall on every request.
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

    // A feat::Loc as an LSP Location against root `r`'s modules; `lm` keeps the last module's line starts.
    fn loc_json(self: &Self, r: usize, l: &feat::Loc, lm: &mut LsMemo) json::JSON {
        let src = self.roots.at(r).pkg.source_of(l.module as usize);
        lm.update(r, l.module, src);
        let mut o = json::JSON::object();
        o.emplace("uri", json::JSON::string(text::path_to_uri(self.roots.at(r).files.at(l.module as usize).as_str())));
        o.emplace("range", range_json(src, &lm.ls, l.start, l.end - l.start));
        return o;
    }

    // The open build.toml a positional request names, and the byte offset in it; -1 when the request is
    // not about a manifest. The document text is the editor's, so it is current between keystrokes.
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

    // Definition (or, when `of_type`, type definition) of the symbol at the request's position.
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

    // Reference sites for definition `d` (resolved in root `r0`) across EVERY built root, deduped
    // by canonical file + span. The cross-package hop matches on (defining file, kind, name text)
    // the temporary symbol identity until compiler-API symbol ids exist.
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
        // dedupe by canonical file + span (the same file appears in several packages): sort keyed
        // copies once, then drop equal neighbours: deterministic order, O(n log n) not quadratic.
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
            // Bounded result batch (initializationOptions.maxResults).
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

    // Canonical file path of module `m` in root `r`.
    const fn self_def_file(self: &Self, r: usize, m: usize) str {
        return self.roots.at(r).files.at(m).as_str();
    }

    // True when `path` sits inside a workspace folder.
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
        // Reject targets whose definition is outside the workspace (std/ffi of an installed compiler).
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
        // A rename may only touch files inside the workspace: in a normal project the installed std/ffi
        // live next to the compiler binary (outside) and stay protected; in a workspace that contains its
        // own std (the compiler repo itself) renaming std symbols is legitimate first-party work.
        let def_file = self.self_def_file(h.r, d.module as usize);
        if !self.in_workspace(def_file) {
            send_error(f, req.at_key("id"), -32803, "cannot rename: the definition is outside the workspace (std/ffi)");
            return;
        }
        // The rename set: the definition plus its interface relations (an interface method renames
        // its declaration and every conformer together).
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
        // Group per canonical file, sort each group by DESCENDING offset, reject overlaps.
        let mut files = Vector::<String>::new();
        let mut per = Vector::<Vector<RefHit>>::new();
        for i in 0..hits.len() {
            let rh = *hits.at(i);
            let fp = self.roots.at(rh.r as usize).files.at(rh.m as usize).as_str();
            if !self.in_workspace(fp) {
                // Outside files never receive edits.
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
            // Descending start (end breaks a tie), so each edit leaves the offsets before it intact.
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

    // Formatting / semantic tokens / completion.

    fn on_formatting(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let di = self.find_doc(doc_uri(req));
        if di < 0 {
            respond_null(f, req);
            return;
        }
        let doc = self.docs.index_mut(di as usize);
        let mut formatted = String::new();
        if !dutil::format_source(&mut doc.txt, &doc.path, 120, &mut formatted) {
            // Unparseable or comment-check tripped: never destructive.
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

    // The encoded token data (LSP 5-int groups) for module `m` of root `r`, windowed to
    // [w_start, w_end) byte offsets.
    fn token_data(self: &Self, r: usize, m: usize, w_start: u32, w_end: u32) Vector<u32> {
        let pkg = &self.roots.at(r).pkg;
        let toks = feat::semantic_tokens(pkg, m);
        let src = pkg.source_of(m);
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

    const fn data_json(data: &Vector<u32>) json::JSON {
        let mut arr = json::JSON::array();
        arr.reserve(data.len());
        for i in 0..data.len() {
            arr.push_back(json::JSON::integer(*data.at(i)));
        }
        return arr;
    }

    // The semantic-token cache slot of `uri`, or tok_uris.len() when it has none.
    const fn token_slot(self: &Self, uri: str) usize {
        for i in 0..self.tok_uris.len() {
            if self.tok_uris.at(i).as_str() == uri {
                return i;
            }
        }
        return self.tok_uris.len();
    }

    // Remember `data` as URI's latest full result and hand back its new resultId.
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

    // Forget `uri`'s semantic-token state (its document closed).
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
        let h = self.doc_hit(uri);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        // Range request: keep only tokens intersecting the requested window.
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

    // SemanticTokens/full/delta: one splice edit (common prefix/suffix diff) against the cached
    // previous full result; an unknown or stale previousResultId answers with a fresh full result.
    fn on_semantic_tokens_delta(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let uri = doc_uri(req);
        let mut prev_id = "";
        if let Some(params) = req.value("params") {
            prev_id = params.value_str("previousResultId");
        }
        let h = self.doc_hit(uri);
        if !h.ok {
            respond_null(f, req);
            return;
        }
        let src_len = self.roots.at(h.r).pkg.modules.at(h.m).orig_source().len();
        let data = self.token_data(h.r, h.m, 0, src_len as u32);
        // The cached previous result for this URI, when its id matches the request: taken out of
        // the cache, which this response's result replaces.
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

    // The probe text: `txt` with `__lsp_c` (variant 1: `__lsp_c;`, variant 2: `__lsp_c>` for a type
    // argument list being typed) spliced at the cursor.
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

    // Does `synth` lex and parse on its own? Decided before the live package takes it, so a probe
    // that does not parse never touches the package.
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

    // Completion through a probe: splice `__lsp_c` (then `__lsp_c;`, then `__lsp_c>`, until one parses) at the
    // cursor: the mid-edit buffer rarely parses; the probe usually makes it. The owning root's live
    // package takes the parsing probe as one incremental round (a body edit: milliseconds), answers,
    // and takes the real buffers back in a second round. A document without a built root, the
    // parity mode, or a round outside the incremental domain (the root is rebuilt first) fall back
    // to a throwaway package. The probe's own type error is irrelevant: the typechecker still
    // assigns the receiver's type. `member` picks member vs general completion.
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
        // Fast path: swap ONLY module `m` in place, resolve+typecheck it, complete, and restore in O(1).
        // Leaves all other modules, package/item indexes, hydrated bodies, and bc_pending untouched.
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

    // A throwaway package with the probe overlay, its completions read and the package dropped.
    fn complete_via_fresh_probe(self: &Self, path: str, txt: str, off: u32, member: bool) Vector<feat::CompItem> {
        let mut out = Vector::<feat::CompItem>::new();
        // The first probe that parses, else the first two in turn.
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
            // Root parameters: the owning root when the doc has one, the per-file recipe otherwise.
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

    // Stable sort-category prefix per CompletionItemKind: locals first, members, then functions,
    // types, modules, keywords last. The label breaks ties, so order is stable across revisions.
    const fn sort_prefix(kind: i32) str<'static> {
        if kind == 6 {
            // Locals / parameters.
            return "0";
        }
        if kind == 5 || kind == 2 || kind == 20 {
            // Fields, methods, enum members.
            return "1";
        }
        if kind == 3 {
            // Functions.
            return "2";
        }
        if kind == 22 || kind == 13 || kind == 7 || kind == 8 || kind == 21 {
            // Types, interfaces, constants.
            return "3";
        }
        if kind == 9 {
            // Modules.
            return "4";
        }
        if kind == 14 {
            // Keywords.
            return "9";
        }
        return "5";
    }

    // Render `items` as a CompletionList with stable sortText keys; a repeated label keeps its first offer.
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

    // The attribute argument context at `off`: scanning back inside an unclosed '(' whose head word
    // is preceded by '@' yields that attribute's name ("" = not in an attribute argument list).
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
        // The word (possibly dotted) before the '('.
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

    fn on_completion(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let mut moff: usize = 0;
        let mdi = self.manifest_hit(req, &mut moff);
        if mdi >= 0 {
            let mut arr = json::JSON::array();
            let items = btoml::completions(&self.docs.at(mdi as usize).txt, moff);
            for i in 0..items.len() {
                let mut it = json::JSON::object();
                it.emplace("label", json::JSON::str(&items.at(i).label));
                // Keyword.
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
        // Context detection: walk back over the identifier being typed, then classify by what
        // precedes it: '@' (attribute), an attribute argument list, '.', '::', a leading
        // `import`, or a label quote. Everything else is general scope completion.
        let mut ws = off as usize;
        while ws > 0 && text::ident_byte(txt[ws - 1]) {
            ws -= 1;
        }
        let prev = if ws > 0 {
            txt[ws - 1]
        } else {
            0u8
        };
        // An attribute path may continue with '.': "@fmt.sk<cursor>" walks back over "fmt."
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
                // The bodies of a document the client never opened may be released.
                analysis::ensure_bodies(&mut self.roots[r as usize].pkg, m as usize);
            }
        }
        let have_ast = m >= 0 && self.roots.at(r as usize).pkg.modules.at(m as usize).has_ast;
        if at_attr {
            items = feat::complete_attributes();
            if have_ast {
                feat::complete_custom_attributes(&self.roots.at(r as usize).pkg, m as usize, &mut items);
            }
        } else if prev == b'\'' {
            if have_ast {
                items = feat::complete_labels(&self.roots.at(r as usize).pkg, m as usize, off);
            }
        } else if line_head == "import" {
            if r >= 0 {
                items = feat::complete_import_paths(&self.roots.at(r as usize).pkg);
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
                if dot || path2 {
                    // When the buffer already parsed cleanly, try the live AST first before probing.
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
                    // Broken buffer, or a declaration that did not parse: complete from a probe
                    // build; the last analysis, or keywords alone, if even that fails.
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

    // The TextEdit of lint fix `d` (fix kinds 0, 1, 2 and 4, see analysis::DiagRec) against `src`.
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

    // `edits` for module `m` of root `r` as a WorkspaceEdit JSON.
    fn workspace_edit(self: &Self, r: usize, m: usize, edits: json::JSON) json::JSON {
        let uri = text::path_to_uri(self.roots.at(r).files.at(m).as_str());
        let mut changes = json::JSON::object();
        changes.emplace(&uri, edits);
        let mut we = json::JSON::object();
        we.emplace("changes", changes);
        return we;
    }

    // One lint fix (diags[k] of root r, module m, whose line starts are `ls`) as a WorkspaceEdit JSON.
    fn fix_edit_json(self: &Self, r: usize, m: usize, k: usize, ls: &Vector<u32>) json::JSON {
        let src = self.roots.at(r).pkg.source_of(m);
        let mut edits = json::JSON::array();
        edits.push_back(Server::fix_text_edit(self.roots.at(r).diags.at(k), src, ls));
        return self.workspace_edit(r, m, edits);
    }

    // Every machine-applicable fix of module `m` as ONE WorkspaceEdit: sorted by descending start,
    // overlapping fixes dropped (first by position wins), so applying the set is always safe.
    fn fixall_edit_json(self: &Self, r: usize, m: usize, ls: &Vector<u32>) json::JSON {
        let src = self.roots.at(r).pkg.source_of(m);
        let diags = &self.roots.at(r).diags;
        // The fixes of module `m` by DESCENDING start; equal starts keep diagnostic order.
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
        let mut low: i64 = -1; // lowest start already emitted (descending walk): overlap guard
        for i in 0..ks.len() {
            let d = diags.at((*ks.at(i)) as usize);
            let fe = astn::pick(d.fix_kind == 1 || d.fix_kind == 2, d.fix_start, d.fix_end);
            if low >= 0 && fe as i64 > low {
                // Overlaps the fix kept before it: drop it.
                continue;
            }
            edits.push_back(Server::fix_text_edit(d, src, ls));
            low = d.fix_start;
        }
        return self.workspace_edit(r, m, edits);
    }

    // The diagnostic echo attached to an action so the client pins it to its squiggle.
    fn diag_echo(self: &Self, r: usize, m: usize, k: usize, ls: &Vector<u32>) json::JSON {
        let src = self.roots.at(r).pkg.source_of(m);
        let d = self.roots.at(r).diags.at(k);
        let dj = diag_json(range_json(src, ls, d.start, d.len), d.severity, d.code, "super-c", &d.msg);
        let mut dl = json::JSON::array();
        dl.push_back(dj);
        return dl;
    }

    // The `name` inside the first single-quote pair of `msg` ("" when there is none).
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

    // Code actions: machine-applicable lint fixes as `quickfix` actions, one `source.fixAll` action
    // covering the file's whole safe set, plus semantic quick fixes (add a missing import, insert a
    // missing interface method). `context.only` filters by kind; a client without code-action
    // LITERAL support gets nothing (this server defines no commands). With client resolveSupport for
    // `edit`, lint-fix actions return lazily and codeAction/resolve builds the edit after
    // revalidating the revision.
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
        // context.only: absent = everything; present = the listed kind prefixes.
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
                // No overlap with the requested range.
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
            // Semantic quick fixes from error diagnostics (always eager: the edits are cheap).
            if want_quickfix && d.severity == 1 {
                let nm = Server::quoted_name(&d.msg);
                if nm.len() != 0 && d.msg.as_str().starts_with("cannot find") {
                    // Candidates come from EVERY built root: an unimported module is by definition
                    // outside this package's closure, so it usually lives in the workspace batch.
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
                            // Several candidates: offer the closest few, not a wall.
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

    // CodeAction/resolve: build the deferred `edit` after revalidating that nothing changed since
    // the action was offered (same revision, and the diagnostic still carries the same fix).
    fn on_code_action_resolve(self: &mut Self, req: &json::JSON, f: *mut stdio::FILE) {
        let po = req.value("params");
        if po.is_none() {
            send_error(f, req.at_key("id"), -32602, "missing code action");
            return;
        }
        let action = po.unwrap();
        let da = action.value("data");
        if da.is_none() {
            // Nothing deferred: hand the action back unchanged.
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

    // Project-state notifications.

    // Watched-file changes: a build.toml change reloads that folder's manifest (keeping the last
    // valid model when the new one fails to parse); a .spc save matching an already-open editor
    // overlay is a no-op; a closed .spc modified on disk updates its manifest root incrementally.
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
                        let kind = ch.value_i64("type", 2); // 1 Created, 2 Changed, 3 Deleted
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
                            // Modified on disk (`type == 2`): if the file is open and its editor
                            // buffer already matches disk (normal Cmd+S save), skip rebuild.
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

    // Reload the manifest owning `manifest_path` (folder = its directory). An unparseable manifest
    // keeps the previous project model: the last valid model serves until the file parses again.
    // The manifest of a nested project (a directory below a workspace folder) sets the build
    // settings of the batches under it: they analyze again, and the walk that follows regroups its
    // files.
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
            // Invalid: keep the last valid model.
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
            // A manifest appeared in a folder that had none.
            let primary = folder.as_str() == self.ws_root.as_str();
            self.add_folder_root(&folder, primary);
        }
        self.set_out_skip(&folder, &man.out_dir);
    }

    // Folder add/remove: added folders gain manifest/sweep roots on the next round; removed folders
    // drop every root they own.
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

    // Navigation and information requests.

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
            // Text.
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

    // Hierarchical DocumentSymbol trees when the client negotiated them, flat SymbolInformation
    // otherwise.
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
        // Hits from every built root's workspace modules (std/ffi noise stays out of workspace symbol
        // lists), each root capped before the merge, so a filtered-out module never uses up the cap.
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
        // The same file appears in several packages: sort by (file, start), keep one per site.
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
            // Innermost-first chain nests via `parent`.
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
            // Type.
            o.emplace("kind", json::JSON::integer(1));
            arr.push_back(o);
        }
        respond(f, req.at_key("id"), &arr);
    }
    // Pull diagnostics.

    // The complete current diagnostic list for `uri`, assembled from every built root's retained
    // records: exactly the sources a publish round uses.
    fn current_diags_for(self: &Self, uri: str) json::JSON {
        // Published URIs carry the CANONICAL path; reuse open document's cached path when open.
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
        }
        let want = text::path_to_uri(&path);
        for i in 0..ps.uris.len() {
            if ps.uris.at(i).as_str() == want.as_str() || ps.uris.at(i).as_str() == uri {
                return replace(ps.arrs.index_mut(i), json::JSON::default());
            }
        }
        return json::JSON::array();
    }

    // TextDocument/diagnostic: a full report with a content-derived stable resultId; when the
    // client's previousResultId matches the current content, an `unchanged` report instead.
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

    // Call and type hierarchy.

    // A CallHierarchyItem / TypeHierarchyItem for declaration `d` in root `r`. `data` carries the
    // defining file's URI and the name-span offset, so a later incoming/outgoing/related request can
    // re-resolve the declaration on the current revision.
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

    // The (root, module, offset) a hierarchy item's `data` names, re-resolved on the current state.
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
            // Not on a function name: the function whose body contains the cursor.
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

    // Resolve `locate` (when `!hier`) or `hier_locate` (when `hier`) plus `def_at`, responding
    // null and returning false if either fails.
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
        // Group reference sites by their enclosing function (RefHit.s reused as the fn node id). The
        // hits come grouped by file, so each module's functions and line starts are computed once.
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
        // The callee's own body may belong to a closed document.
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

    // typeHierarchy/supertypes (`up` = true): the interfaces a type conforms to.
    // typeHierarchy/subtypes: an interface's conforming types.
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
            // The name span resolves back to the declaration it names.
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
