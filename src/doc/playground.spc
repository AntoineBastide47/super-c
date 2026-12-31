// Client-side WebAssembly compiler playground assets and bundle staging for `super-c doc`.
// Emits the browser playground workspace (`play.html` main body, `play.js`, `play-worker.js`)
// with a complete in-memory WASI Preview 1 runtime, and optionally stages `super-c.wasm` plus a
// deterministic `std-bundle.json` snapshot of `std/` and `ffi/` under `<out_dir>/play/`.
import ast::ast as ast;
import build_system::objcache as ocache;
import driver::util as dutil;
import lsp::json as ljson;
import module::loader as loader;
import std::platform::env as penv;
import std::platform::fs as pfs;
import std::platform::process as process;
import target::table as tgt;

fn join_path(dir: str, rel: str) String {
    let mut out = String::from_str(dir);
    if out.len() != 0 && out.as_str()[out.len() - 1] != b'/' {
        out.push_byte(b'/');
    }
    out.push_str(rel);
    return out;
}

fn push_json_str(out: &mut String, s: str) {
    out.push_byte(b'"');
    for i in 0..s.len() {
        let b = s[i];
        if b == b'"' {
            out.push_str("\\\"");
        } else if b == b'\\' {
            out.push_str("\\\\");
        } else if b == b'\n' {
            out.push_str("\\n");
        } else if b == b'\r' {
            out.push_str("\\r");
        } else if b == b'\t' {
            out.push_str("\\t");
        } else if b < 0x20 {
            out.push_str("\\u00");
            let hi = b >> 4 & 0xF;
            let lo = b & 0xF;
            let hex = "0123456789abcdef";
            out.push_byte(hex[hi as usize]);
            out.push_byte(hex[lo as usize]);
        } else {
            out.push_byte(b);
        }
    }
    out.push_byte(b'"');
}

fn read_file_bytes(path: str) (bool, Vector<u8>) {
    let mut out = Vector::<u8>::new();
    let mut f = switch pfs::open(path, pfs::OpenOptions { read: true }) {
        Ok(fh) => fh,
        Err(_) => {
            return false, out;
        },
    };
    let mut buf: [u8; 65536] = [0; 65536];
    let sl = unsafe SliceMut::<u8> { ptr: &mut buf[0], len: 65536 };
    loop {
        let n = switch f.read(sl) {
            Ok(k) => k,
            Err(_) => {
                let _ = f.close();
                return false, out;
            },
        };
        if n == 0 {
            break;
        }
        for i in 0..n {
            out.push(buf[i]);
        }
    }
    let _ = f.close();
    return true, out;
}

fn collect_spc_tree(base_dir: str, vfs_prefix: str, out: &mut Vector<(String, String)>) bool {
    let opened = pfs::read_dir(base_dir);
    if opened.is_err() {
        return false;
    }
    let mut d = opened.unwrap();
    let mut names = Vector::<String>::new();
    while let Some(Ok(e)) = d.next() {
        if e.name.len() == 0 || e.name[0] == b'.' {
            continue;
        }
        names.push(String::from_str(e.name));
    }
    names.sort();
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        let disk_path = join_path(base_dir, nm);
        let vpath = join_path(vfs_prefix, nm);
        switch pfs::stat(&disk_path) {
            Ok(md) => {
                if md.kind == pfs::FileKind::Dir {
                    if !collect_spc_tree(&disk_path, &vpath, out) {
                        return false;
                    }
                } else if nm.ends_with(".spc") {
                    out.push((vpath, disk_path));
                }
            },
            Err(_) => {},
        }
    }
    return true;
}

pub(package) fn push_base64_bytes(out: &mut String, data: []u8) {
    let tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let n = data.len();
    let mut i: usize = 0;
    while i + 3 <= n {
        let v = data[i] as u32 << 16 | data[i + 1] as u32 << 8 | data[i + 2] as u32;
        out.push_byte(tbl[(v >> 18 & 63) as usize]);
        out.push_byte(tbl[(v >> 12 & 63) as usize]);
        out.push_byte(tbl[(v >> 6 & 63) as usize]);
        out.push_byte(tbl[(v & 63) as usize]);
        i += 3;
    }
    let rem = n - i;
    if rem == 1 {
        let v = data[i] as u32 << 16;
        out.push_byte(tbl[(v >> 18 & 63) as usize]);
        out.push_byte(tbl[(v >> 12 & 63) as usize]);
        out.push_byte(b'=');
        out.push_byte(b'=');
    } else if rem == 2 {
        let v = data[i] as u32 << 16 | data[i + 1] as u32 << 8;
        out.push_byte(tbl[(v >> 18 & 63) as usize]);
        out.push_byte(tbl[(v >> 12 & 63) as usize]);
        out.push_byte(tbl[(v >> 6 & 63) as usize]);
        out.push_byte(b'=');
    }
}

fn push_base64(out: &mut String, data: &Vector<u8>) {
    push_base64_bytes(out, data.as_slice());
}

fn collect_cache_dir(base_dir: str, sub: str, out: &mut Vector<(String, String)>) {
    let dir = join_path(base_dir, sub);
    let opened = pfs::read_dir(&dir);
    if opened.is_err() {
        return;
    }
    let mut d = opened.unwrap();
    let mut names = Vector::<String>::new();
    while let Some(Ok(e)) = d.next() {
        if e.name.len() == 0 || e.name == "." || e.name == ".." || e.name == ".sweep" || e.name == ".lock" || e.name.ends_with(
            ".tmp",
        ) {
            continue;
        }
        names.push(String::from_str(e.name));
    }
    names.sort();
    for i in 0..names.len() {
        let nm = names.at(i).as_str();
        let rel = join_path(sub, nm);
        let disk = join_path(&dir, nm);
        if let Ok(md) = pfs::stat(&disk) {
            if md.kind == pfs::FileKind::Dir {
                collect_cache_dir(base_dir, &rel, out);
            } else if md.kind == pfs::FileKind::File {
                out.push((rel, disk));
            }
        }
    }
}

const WARM_CODE: str<'static> = "import std::simd;\npub fn main() i32 {\n    let mut v = Vector::<i64>::new();\n    v.push(1);\n    let mut s = String::from_str(\"ok\");\n    s.format_into(\" {}\", v[0]);\n    let a: f32x4 = [1.0, 2.0, 3.0, 4.0];\n    println(\"{} {}\", s.as_str(), simd::reduce_add_ordered(a));\n    return 0;\n}\n";
const WARM_TEST_CODE: str<'static> = "@test\npub fn warm_ok() {\n    assert_eq(1 + 1, 2);\n}\n";
const WARM_BENCH_CODE: str<'static> = "import std::testing::bench as bench;\n@bench\npub fn warm_bench(b: &mut bench::Bencher) {\n    while b.running() {\n        bench::black_box(1u64);\n    }\n}\n";

fn push_hex64(out: &mut String, v: u64) {
    let hex = "0123456789abcdef";
    for i in 0..16usize {
        let shift = (15 - i) * 4;
        let nib = v >> shift as u64 & 0xF;
        out.push_byte(hex[nib as usize]);
    }
}

fn play_bundle_key(wasm_bytes: []u8, std_bundle: str) String {
    let mut h1: u64 = 0x9E3779B97F4A7C15u64;
    let mut h2: u64 = 0xBF58476D1CE4E5B9u64;
    let tag = "play-doc-v2";
    ocache::ch_mix_bytes(&mut h1, &mut h2, tag.ptr(), tag.len());
    let cid = dutil::tuc_id();
    let cid_bytes: [u8; 8] = [
        (cid & 0xFF) as u8,
        (cid >> 8 & 0xFF) as u8,
        (cid >> 16 & 0xFF) as u8,
        (cid >> 24 & 0xFF) as u8,
        (cid >> 32 & 0xFF) as u8,
        (cid >> 40 & 0xFF) as u8,
        (cid >> 48 & 0xFF) as u8,
        (cid >> 56 & 0xFF) as u8,
    ];
    ocache::ch_mix_bytes(&mut h1, &mut h2, &cid_bytes[0], 8);
    if wasm_bytes.len() != 0 {
        ocache::ch_mix_bytes(&mut h1, &mut h2, wasm_bytes.as_ptr(), wasm_bytes.len());
    }
    if std_bundle.len() != 0 {
        ocache::ch_mix_bytes(&mut h1, &mut h2, std_bundle.ptr(), std_bundle.len());
    }
    ocache::ch_mix_bytes(&mut h1, &mut h2, WARM_CODE.ptr(), WARM_CODE.len());
    ocache::ch_mix_bytes(&mut h1, &mut h2, WARM_TEST_CODE.ptr(), WARM_TEST_CODE.len());
    ocache::ch_mix_bytes(&mut h1, &mut h2, WARM_BENCH_CODE.ptr(), WARM_BENCH_CODE.len());
    for ei in 0..5usize {
        let ex = example_source_at(ei);
        ocache::ch_mix_bytes(&mut h1, &mut h2, ex.ptr(), ex.len());
    }
    let mut out = String::with_capacity(32);
    push_hex64(&mut out, h1);
    push_hex64(&mut out, h2);
    return out;
}

fn try_load_play_cache(cache_root: str, key: str, play_dir: str) (bool, usize, bool) {
    if cache_root.len() == 0 {
        return false, 0, false;
    }
    let cdir = join_path(cache_root, key);
    let c_cache = join_path(&cdir, "cache-bundle.json");
    let c_meta = join_path(&cdir, "cache-files.txt");
    let c_lsp = join_path(&cdir, "examples-lsp.json");
    let meta = switch loader::read_file(&c_meta) {
        Some(s) => s,
        None => {
            return false, 0, false;
        },
    };
    let nfiles = meta.as_str().trim().parse_u64().unwrap_or(0) as usize;
    if nfiles == 0 {
        return false, 0, false;
    }
    let (ok_c, cbytes) = read_file_bytes(&c_cache);
    if !ok_c || cbytes.len() == 0 {
        return false, 0, false;
    }
    let (ok_l, lbytes) = read_file_bytes(&c_lsp);
    if !ok_l || lbytes.len() == 0 {
        return false, 0, false;
    }
    let dst_cache = join_path(play_dir, "cache-bundle.json");
    let dst_lsp = join_path(play_dir, "examples-lsp.json");
    let cslice = unsafe Slice::<u8> { ptr: cbytes.as_ptr(), len: cbytes.len() };
    let lslice = unsafe Slice::<u8> { ptr: lbytes.as_ptr(), len: lbytes.len() };
    if pfs::publish(&dst_cache, cslice).is_err() || pfs::publish(&dst_lsp, lslice).is_err() {
        return false, 0, false;
    }
    return true, nfiles, true;
}

fn save_play_cache(cache_root: str, key: str, cache_json: str, cache_files: usize, lsp_json: str) {
    if cache_root.len() == 0 || cache_files == 0 || cache_json.len() == 0 || lsp_json.len() == 0 {
        return;
    }
    let cdir = join_path(cache_root, key);
    if pfs::mkdir_all(&cdir).is_err() {
        return;
    }
    let c_cache = join_path(&cdir, "cache-bundle.json");
    let c_lsp = join_path(&cdir, "examples-lsp.json");
    let c_meta = join_path(&cdir, "cache-files.txt");
    if pfs::publish(&c_cache, ast::str_bytes(cache_json)).is_err() {
        return;
    }
    if pfs::publish(&c_lsp, ast::str_bytes(lsp_json)).is_err() {
        return;
    }
    let mut meta = String::new();
    meta.push_u64(cache_files as u64);
    meta.push_byte(b'\n');
    let _ = pfs::publish(&c_meta, ast::str_bytes(&meta));
}

fn build_lsp_requests(uri: str, root_uri: str) String {
    let mut reqs = String::with_capacity(8192);
    let mut init_b = String::new();
    init_b.push_str("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"rootUri\":");
    push_json_str(&mut init_b, root_uri);
    init_b.push_str(",\"capabilities\":{}}}");
    push_lsp_frame(&mut reqs, &init_b);
    push_lsp_frame(&mut reqs, "{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");

    for ei in 0..5usize {
        let src = example_source_at(ei);
        let ver = (ei + 1) as u64;
        let mut ch = String::new();
        if ei == 0 {
            ch.push_str(
                "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{\"textDocument\":{\"uri\":",
            );
            push_json_str(&mut ch, uri);
            ch.push_str(",\"languageId\":\"super-c\",\"version\":1,\"text\":");
            push_json_str(&mut ch, src);
            ch.push_str("}}}");
        } else {
            ch.push_str(
                "{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{\"textDocument\":{\"uri\":",
            );
            push_json_str(&mut ch, uri);
            ch.format_into(",\"version\":{}}},\"contentChanges\":[{{\"text\":", ver);
            push_json_str(&mut ch, src);
            ch.push_str("}]}}");
        }
        push_lsp_frame(&mut reqs, &ch);

        let tid = 10 + ei as u64 * 2;
        let hid = tid + 1;
        let mut tr = String::new();
        tr.format_into(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"textDocument/semanticTokens/full\",\"params\":{{\"textDocument\":{{\"uri\":",
            tid,
        );
        push_json_str(&mut tr, uri);
        tr.push_str("}}}");
        push_lsp_frame(&mut reqs, &tr);

        let mut hr = String::new();
        hr.format_into(
            "{{\"jsonrpc\":\"2.0\",\"id\":{},\"method\":\"textDocument/inlayHint\",\"params\":{{\"textDocument\":{{\"uri\":",
            hid,
        );
        push_json_str(&mut hr, uri);
        hr.format_into(
            "}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":{},\"character\":0}}}}}}}}",
            line_count_of(src),
        );
        push_lsp_frame(&mut reqs, &hr);
    }
    push_lsp_frame(&mut reqs, "{\"jsonrpc\":\"2.0\",\"id\":99,\"method\":\"shutdown\",\"params\":null}");
    push_lsp_frame(&mut reqs, "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}");
    return reqs;
}

fn parse_examples_lsp_output(raw: str) String {
    let mut toks: [String; 5] = [
        String::from_str("[]"),
        String::from_str("[]"),
        String::from_str("[]"),
        String::from_str("[]"),
        String::from_str("[]"),
    ];
    let mut hints: [String; 5] = [
        String::from_str("[]"),
        String::from_str("[]"),
        String::from_str("[]"),
        String::from_str("[]"),
        String::from_str("[]"),
    ];
    let mut pos: usize = 0;
    while pos < raw.len() {
        let sep_rel = raw.slice(pos, raw.len()).find("\r\n\r\n");
        if sep_rel < 0 {
            break;
        }
        let sep = pos + sep_rel as usize;
        let hdr = raw.slice(pos, sep);
        let cl_rel = hdr.find("Content-Length:");
        if cl_rel < 0 {
            break;
        }
        let len_s = hdr.slice(cl_rel as usize + 15, hdr.len()).trim();
        let blen = len_s.parse_u64().unwrap_or(0) as usize;
        let start = sep + 4;
        if blen == 0 || start + blen > raw.len() {
            break;
        }
        let body = raw.slice(start, start + blen);
        pos = start + blen;
        if let Ok(obj) = ljson::parse(body) {
            let id = obj.value_i64("id", -1);
            if id >= 10 && id < 20 {
                let ei = ((id - 10) / 2) as usize;
                let is_hint = (id - 10) % 2 == 1;
                if let Some(res) = obj.value("result") {
                    if is_hint {
                        if res.is_array() {
                            hints[ei] = res.dump();
                        }
                    } else if let Some(data) = res.value("data") {
                        if data.is_array() {
                            toks[ei] = data.dump();
                        }
                    }
                }
            }
        }
    }

    let mut out = String::with_capacity(4096);
    out.push_byte(b'{');
    for ei in 0..5usize {
        if ei != 0 {
            out.push_byte(b',');
        }
        push_json_str(&mut out, EXAMPLE_NAMES[ei]);
        out.push_str(":{\"diagnostics\":[],\"semanticTokens\":");
        out.push_string(&toks[ei]);
        out.push_str(",\"inlayHints\":");
        out.push_string(&hints[ei]);
        out.push_byte(b'}');
    }
    out.push_str("}\n");
    return out;
}

// Pre-build `cache-bundle.json` (`.prove`, `.obj`, `.play_build`, `.inspect`) and
// `examples-lsp.json` using the host compiler, running all target warmups and the LSP server in
// parallel when `jobs > 1` and reusing content-addressed snapshots under `<cache_base>/.play_doc`.
fn stage_wasm_warm(play_dir: str, std_dir: str, jobs: u32, wasm_bytes: []u8, std_bundle: str) (usize, bool) {
    if PLATFORM == Platform::Wasm || std_dir.len() == 0 {
        return 0, false;
    }
    let cache_root = ocache::play_doc_dir();
    let key = play_bundle_key(wasm_bytes, std_bundle);
    let (hit, cached_files, cached_lsp) = try_load_play_cache(&cache_root, &key, play_dir);
    if hit {
        return cached_files, cached_lsp;
    }

    let exe = dutil::exe_path();
    if exe.len() == 0 {
        return 0, false;
    }
    let tmp_base = pfs::temp_dir().unwrap_or(String::from_str("/tmp"));
    let pid = process::pid().unwrap_or(1);
    let tmp_dir = format("{}/sc_play_cache_{}", tmp_base.as_str(), pid);
    let lsp_dir = format("{}/sc_play_lsp_{}", tmp_base.as_str(), pid);
    let _ = pfs::remove_all(&tmp_dir);
    let _ = pfs::remove_all(&lsp_dir);
    let cache_dir = join_path(&tmp_dir, "cache");
    let build_dir = join_path(&cache_dir, ".play_build");
    let test_build_dir = join_path(&cache_dir, ".play_build_test");
    let bench_build_dir = join_path(&cache_dir, ".play_build_bench");
    if pfs::mkdir_all(&cache_dir).is_err() || pfs::mkdir_all(&build_dir).is_err() || pfs::mkdir_all(&test_build_dir).is_err() || pfs::mkdir_all(
        &bench_build_dir,
    ).is_err() || pfs::mkdir_all(&lsp_dir).is_err() {
        let _ = pfs::remove_all(&tmp_dir);
        let _ = pfs::remove_all(&lsp_dir);
        return 0, false;
    }
    let warm_src = join_path(&tmp_dir, "warmup.spc");
    let warm_out = join_path(&tmp_dir, "out.wasm");
    let warm_test_src = join_path(&tmp_dir, "warm_test.spc");
    let warm_test_out = join_path(&tmp_dir, "test.wasm");
    let warm_bench_src = join_path(&tmp_dir, "warm_bench.spc");
    let warm_bench_out = join_path(&tmp_dir, "bench.wasm");
    if pfs::publish(&warm_src, ast::str_bytes(WARM_CODE)).is_err() || pfs::publish(
        &warm_test_src,
        ast::str_bytes(WARM_TEST_CODE),
    ).is_err() || pfs::publish(&warm_bench_src, ast::str_bytes(WARM_BENCH_CODE)).is_err() {
        let _ = pfs::remove_all(&tmp_dir);
        let _ = pfs::remove_all(&lsp_dir);
        return 0, false;
    }

    let btoml = join_path(&lsp_dir, "build.toml");
    let main_spc = join_path(&lsp_dir, "main.spc");
    let in_path = join_path(&lsp_dir, "in.lsp");
    let out_path = join_path(&lsp_dir, "out.lsp");
    let uri = format("file://{}", main_spc.as_str());
    let root_uri = format("file://{}", lsp_dir.as_str());
    let reqs = build_lsp_requests(&uri, &root_uri);
    let lsp_ready = pfs::publish(&btoml, ast::str_bytes("bin = \"main\"\nroot = \"main.spc\"\n")).is_ok() && pfs::publish(
        &main_spc,
        ast::str_bytes(EXAMPLE_HELLO),
    ).is_ok() && pfs::publish(&in_path, ast::str_bytes(&reqs)).is_ok();

    let mut env_buf = Vector::<String>::new();
    let mut env_views = Vector::<str>::new();
    let mut lsp_env_buf = Vector::<String>::new();
    let mut lsp_env_views = Vector::<str>::new();
    if let Ok(vars) = penv::vars() {
        let mut it = vars.iter();
        while let Some((k, v)) = it.next() {
            if k != "SC_CACHE_DIR" && k != "SC_STD_DIR" && k != "WASI_SYSROOT" && k != "WASI_SDK_PATH" && k != "SC_NO_CACHE" && k != "SC_NO_EMIT_CACHE" {
                env_buf.push(format("{}={}", k, v));
            }
            if k != "SC_STD_DIR" && k != "WASI_SYSROOT" {
                lsp_env_buf.push(format("{}={}", k, v));
            }
        }
    }
    env_buf.push(format("SC_CACHE_DIR={}", cache_dir.as_str()));
    env_buf.push(format("SC_STD_DIR={}", std_dir));
    env_buf.push(String::from_str("WASI_SYSROOT=/sysroot"));
    for i in 0..env_buf.len() {
        env_views.push(env_buf.at(i).as_str());
    }
    lsp_env_buf.push(format("SC_STD_DIR={}", std_dir));
    lsp_env_buf.push(String::from_str("WASI_SYSROOT=/sysroot"));
    for i in 0..lsp_env_buf.len() {
        lsp_env_views.push(lsp_env_buf.at(i).as_str());
    }

    let parallel = jobs > 1;
    let sub_jobs: u32 = if jobs <= 1 {
        1u32
    } else if jobs >= 6 {
        (jobs + 2) / 3
    } else {
        2u32
    };
    let jobs_flag = format("--jobs={}", sub_jobs);
    let out_dir_flag = format("--out-dir={}", build_dir.as_str());
    let test_out_dir_flag = format("--out-dir={}", test_build_dir.as_str());
    let bench_out_dir_flag = format("--out-dir={}", bench_build_dir.as_str());

    let build_argv: [str; 9] = [
        exe.as_str(),
        "build",
        "--target=wasm",
        "-O2",
        jobs_flag.as_str(),
        out_dir_flag.as_str(),
        "-o",
        warm_out.as_str(),
        warm_src.as_str(),
    ];
    let mut build_cmd = process::Command::new(build_argv[0..9]);
    build_cmd.program = Some(exe.as_str());
    build_cmd.cwd = Some(tmp_dir.as_str());
    build_cmd.env = Some(env_views[0..env_views.len()]);
    build_cmd.stdin = process::Redirect::Null;
    build_cmd.stdout = process::Redirect::Null;
    build_cmd.stderr = process::Redirect::Null;

    let mut build_ok = false;
    let mut build_ch: Option<process::Child> = None;
    if let Ok(mut ch) = process::spawn(build_cmd) {
        if parallel {
            build_ch = Some(ch);
        } else if let Ok(st) = ch.wait() {
            build_ok = dutil::exit_code(st) == 0;
        }
    }

    let test_argv: [str; 10] = [
        exe.as_str(),
        "test",
        "--target=wasm",
        "--no-run",
        "-O2",
        jobs_flag.as_str(),
        test_out_dir_flag.as_str(),
        "-o",
        warm_test_out.as_str(),
        warm_test_src.as_str(),
    ];
    let mut test_cmd = process::Command::new(test_argv[0..10]);
    test_cmd.program = Some(exe.as_str());
    test_cmd.cwd = Some(tmp_dir.as_str());
    test_cmd.env = Some(env_views[0..env_views.len()]);
    test_cmd.stdin = process::Redirect::Null;
    test_cmd.stdout = process::Redirect::Null;
    test_cmd.stderr = process::Redirect::Null;

    let mut test_ch: Option<process::Child> = None;
    if let Ok(mut ch) = process::spawn(test_cmd) {
        if parallel {
            test_ch = Some(ch);
        } else {
            let _ = ch.wait();
        }
    }

    let bench_argv: [str; 10] = [
        exe.as_str(),
        "bench",
        "--target=wasm",
        "--no-run",
        "--profile=release",
        jobs_flag.as_str(),
        bench_out_dir_flag.as_str(),
        "-o",
        warm_bench_out.as_str(),
        warm_bench_src.as_str(),
    ];
    let mut bench_cmd = process::Command::new(bench_argv[0..10]);
    bench_cmd.program = Some(exe.as_str());
    bench_cmd.cwd = Some(tmp_dir.as_str());
    bench_cmd.env = Some(env_views[0..env_views.len()]);
    bench_cmd.stdin = process::Redirect::Null;
    bench_cmd.stdout = process::Redirect::Null;
    bench_cmd.stderr = process::Redirect::Null;

    let mut bench_ch: Option<process::Child> = None;
    if let Ok(mut ch) = process::spawn(bench_cmd) {
        if parallel {
            bench_ch = Some(ch);
        } else {
            let _ = ch.wait();
        }
    }

    let mut ins_chs = Vector::<process::Child>::new();
    let targets: []tgt::Target = tgt::TARGETS;
    for ti in 0..targets.len() {
        let row = targets[ti];
        if row.release_asset.len() == 0 || tgt::os(row.os).own_libc {
            continue;
        }
        if !parallel && !build_ok {
            break;
        }
        let tf = format("--target={}", tgt::os(row.os).name);
        let af = format("--arch={}", tgt::isa(row.isa).name);
        let ins_argv: [str; 8] = [
            exe.as_str(),
            "inspect",
            tf.as_str(),
            af.as_str(),
            "--profile=release",
            "--json",
            jobs_flag.as_str(),
            warm_src.as_str(),
        ];
        let mut icmd = process::Command::new(ins_argv[0..8]);
        icmd.program = Some(exe.as_str());
        icmd.cwd = Some(tmp_dir.as_str());
        icmd.env = Some(env_views[0..env_views.len()]);
        icmd.stdin = process::Redirect::Null;
        icmd.stdout = process::Redirect::Null;
        icmd.stderr = process::Redirect::Null;
        if let Ok(mut ich) = process::spawn(icmd) {
            if parallel {
                ins_chs.push(ich);
            } else {
                let _ = ich.wait();
            }
        }
    }

    let mut lsp_ok = false;
    let mut lsp_ch: Option<process::Child> = None;
    if lsp_ready {
        let lsp_argv: [str; 3] = [exe.as_str(), "lsp", "--target=wasm"];
        let mut lcmd = process::Command::new(lsp_argv[0..3]);
        lcmd.program = Some(exe.as_str());
        lcmd.cwd = Some(lsp_dir.as_str());
        lcmd.env = Some(lsp_env_views[0..lsp_env_views.len()]);
        lcmd.stdin = process::Redirect::Path(in_path.as_str());
        lcmd.stdout = process::Redirect::Path(out_path.as_str());
        lcmd.stderr = process::Redirect::Null;
        if let Ok(mut ch) = process::spawn(lcmd) {
            if parallel {
                lsp_ch = Some(ch);
            } else if let Ok(st) = ch.wait() {
                lsp_ok = dutil::exit_code(st) == 0;
            }
        }
    }

    if let Some(mut ch) = build_ch {
        if let Ok(st) = ch.wait() {
            build_ok = dutil::exit_code(st) == 0;
        }
    }
    if let Some(mut ch) = test_ch {
        let _ = ch.wait();
    }
    if let Some(mut ch) = bench_ch {
        let _ = ch.wait();
    }
    for i in 0..ins_chs.len() {
        let _ = ins_chs.index_mut(i).wait();
    }
    if let Some(mut ch) = lsp_ch {
        if let Ok(st) = ch.wait() {
            lsp_ok = dutil::exit_code(st) == 0;
        }
    }

    let mut written: usize = 0;
    let mut cache_json = String::new();
    if build_ok {
        let raw_dir = join_path(&build_dir, "debug/raw");
        let wu_o = join_path(&raw_dir, "warmup.o");
        let wu_inst = join_path(&raw_dir, "warmup__inst.o");
        let wu_man = join_path(&raw_dir, "__sc_manifest");
        let _ = pfs::unlink(&wu_o);
        let _ = pfs::unlink(&wu_inst);
        let _ = pfs::unlink(&wu_man);

        let traw_dir = join_path(&test_build_dir, "debug/raw");
        let tdrop: [str; 4] = ["warm_test.o", "warm_test__inst.o", "__test_main.o", "__sc_manifest"];
        for i in 0..4usize {
            let p = join_path(&traw_dir, tdrop[i]);
            let _ = pfs::unlink(&p);
        }

        let braw_dir = join_path(&bench_build_dir, "bench/release/raw");
        let bdrop: [str; 5] = [
            "warm_bench.o",
            "warm_bench__inst.o",
            "bench_root.o",
            "bench_root__inst.o",
            "__sc_manifest",
        ];
        for i in 0..5usize {
            let p = join_path(&braw_dir, bdrop[i]);
            let _ = pfs::unlink(&p);
        }
        let broom = join_path(&bench_build_dir, "bench_root.spc");
        let _ = pfs::unlink(&broom);

        let mut entries = Vector::<(String, String)>::new();
        collect_cache_dir(&cache_dir, ".obj", &mut entries);
        collect_cache_dir(&cache_dir, ".prove", &mut entries);
        collect_cache_dir(&cache_dir, ".play_build", &mut entries);
        collect_cache_dir(&cache_dir, ".play_build_test", &mut entries);
        collect_cache_dir(&cache_dir, ".play_build_bench", &mut entries);
        collect_cache_dir(&cache_dir, ".inspect", &mut entries);
        cache_json.reserve(65536);
        cache_json.push_byte(b'{');
        for i in 0..entries.len() {
            let (vpath, dpath) = (entries.at(i).0.as_str(), entries.at(i).1.as_str());
            let (rok, bytes) = read_file_bytes(dpath);
            if !rok {
                continue;
            }
            if written != 0 {
                cache_json.push_byte(b',');
            }
            push_json_str(&mut cache_json, vpath);
            cache_json.push_str(":\"");
            push_base64(&mut cache_json, &bytes);
            cache_json.push_byte(b'"');
            written += 1;
        }
        cache_json.push_str("}\n");
        if written != 0 {
            let dst_cache = join_path(play_dir, "cache-bundle.json");
            if pfs::publish(&dst_cache, ast::str_bytes(&cache_json)).is_err() {
                written = 0;
            }
        }
    }
    let _ = pfs::remove_all(&tmp_dir);

    let mut has_lsp = false;
    let mut lsp_json = String::new();
    if lsp_ok {
        if let Some(raw) = loader::read_file(&out_path) {
            lsp_json = parse_examples_lsp_output(&raw);
            let dst_lsp = join_path(play_dir, "examples-lsp.json");
            has_lsp = pfs::publish(&dst_lsp, ast::str_bytes(&lsp_json)).is_ok();
        }
    }
    let _ = pfs::remove_all(&lsp_dir);

    if written != 0 && has_lsp {
        save_play_cache(&cache_root, &key, &cache_json, written, &lsp_json);
    }
    return written, has_lsp;
}

fn push_hex32(out: &mut String, hv: u32) {
    let hex = "0123456789abcdef";
    for i in 0..8usize {
        let shift = (7 - i) * 4;
        let nib = hv >> shift as u32 & 0xF;
        out.push_byte(hex[nib as usize]);
    }
}

const fn hash_bytes32(bytes: []u8) u32 {
    let mut h1: u64 = 0x9E3779B97F4A7C15u64;
    let mut h2: u64 = 0xBF58476D1CE4E5B9u64;
    if bytes.len() != 0 {
        ocache::ch_mix_bytes(&mut h1, &mut h2, bytes.as_ptr(), bytes.len());
    }
    return (h1 ^ h2 ^ (h1 ^ h2) >> 32) as u32;
}

fn push_versioned_url(out: &mut String, base: str, hv: u32) {
    out.push_str(base);
    out.push_str("?v=");
    push_hex32(out, hv);
}

fn worker_asset_url(bundle_hash: u32) String {
    let mut out = String::from_str("play-worker.js?v=");
    let wjs = play_worker_js();
    let mut hv = ast::fnv(wjs) as u32;
    if bundle_hash != 0 {
        hv = (hv ^ bundle_hash).wrapping_mul(16777619u32);
    }
    push_hex32(&mut out, hv);
    return out;
}

const EXAMPLE_NAMES: [str<'static>; 5] = ["hello", "ownership", "contracts", "simd", "collections"];

const EXAMPLE_HELLO: str<'static> = "// Super-C running natively inside your browser via WebAssembly.\npub fn main() i32 {\n    let name = \"Super-C\";\n    println(\"Hello from {} in WebAssembly!\", name);\n    let mut sum: i64 = 0;\n    for i in 1..=10 {\n        sum += i;\n    }\n    println(\"Sum 1..=10 = {}\", sum);\n    return 0;\n}\n";

const EXAMPLE_OWNERSHIP: str<'static> = "// Owned structs, methods, enums, and exhaustive pattern matching.\nenum Shape {\n    Circle(f64),\n    Rect { w: f64, h: f64 },\n}\n\nextend Shape {\n    fn area(self: &Shape) f64 {\n        return switch *self {\n            Shape::Circle(r) => 3.141592653589793 * r * r,\n            Shape::Rect { w, h } => w * h,\n        };\n    }\n}\n\npub fn main() i32 {\n    let shapes = [Shape::Circle(3.0), Shape::Rect { w: 4.0, h: 6.0 }];\n    let mut total: f64 = 0.0;\n    for i in 0..2usize {\n        let a = shapes[i].area();\n        println(\"shape {} area = {:.2}\", i, a);\n        total += a;\n    }\n    println(\"total area = {:.2}\", total);\n    return 0;\n}\n";

const EXAMPLE_CONTRACTS: str<'static> = "// Compile-time proved contracts: requires, ensures, and loop invariants.\nfn clamp(x: i64, lo: i64, hi: i64) i64\n    requires lo <= hi\n    ensures |r| r >= lo && r <= hi\n{\n    if x < lo {\n        return lo;\n    }\n    if x > hi {\n        return hi;\n    }\n    return x;\n}\n\nfn triangle(n: i64) i64\n    requires n >= 0 && n <= 1000\n    ensures |r| r >= 0\n{\n    let mut acc: i64 = 0;\n    let mut i: i64 = 0;\n    while i <= n\n        invariant i >= 0 && i <= n + 1 && acc >= 0 && acc <= i * 1000\n    {\n        acc += i;\n        i += 1;\n    }\n    return acc;\n}\n\npub fn main() i32 {\n    println(\"clamp(42, 0, 10) = {}\", clamp(42, 0, 10));\n    println(\"triangle(100) = {}\", triangle(100));\n    return 0;\n}\n";

const EXAMPLE_SIMD: str<'static> = "// Portable SIMD vectors lowered directly to WebAssembly v128 instructions.\nimport std::simd;\n\npub fn main() i32 {\n    let a: f32x4 = [1.0, 2.0, 3.0, 4.0];\n    let b: f32x4 = [10.0, 20.0, 30.0, 40.0];\n    let prod = a * b;\n    let dot = simd::reduce_add_ordered(prod);\n    println(\"a * b = [{}, {}, {}, {}]\", prod[0], prod[1], prod[2], prod[3]);\n    println(\"dot(a, b) = {}\", dot);\n    return 0;\n}\n";

const EXAMPLE_COLLECTIONS: str<'static> = "// Owned dynamic Vector and String from the Super-C standard library.\npub fn main() i32 {\n    let mut nums = Vector::<i64>::new();\n    for x in [42, 7, 19, 3, 25, 11] {\n        nums.push(x);\n    }\n    // Simple insertion sort in place.\n    for i in 1..nums.len() {\n        let key = nums[i];\n        let mut j = i;\n        while j > 0 && nums[j - 1] > key {\n            nums[j] = nums[j - 1];\n            j -= 1;\n        }\n        nums[j] = key;\n    }\n    let mut line = String::from_str(\"sorted:\");\n    for i in 0..nums.len() {\n        line.format_into(\" {}\", nums[i]);\n    }\n    println(\"{}\", line.as_str());\n    return 0;\n}\n";

const fn example_source_at(idx: usize) str<'static> {
    if idx == 0 {
        return EXAMPLE_HELLO;
    }
    if idx == 1 {
        return EXAMPLE_OWNERSHIP;
    }
    if idx == 2 {
        return EXAMPLE_CONTRACTS;
    }
    if idx == 3 {
        return EXAMPLE_SIMD;
    }
    return EXAMPLE_COLLECTIONS;
}

fn push_lsp_frame(out: &mut String, body: str) {
    out.format_into("Content-Length: {}\r\n\r\n{}", body.len(), body);
}

const fn line_count_of(s: str) usize {
    let mut n: usize = 1;
    for i in 0..s.len() {
        if s[i] == b'\n' {
            n += 1;
        }
    }
    return n;
}

/// Stage `wasm_path` and a deterministic `std-bundle.json` snapshot of `std/` and `ffi/` under
/// `<out_dir>/play/` for the in-browser WebAssembly compiler playground.
///
/// Errors: Returns `(1, "")` if reading `wasm_path`, walking `std_dir`, or writing output fails;
/// `(0, worker_url)` on success.
pub(package) fn stage_wasm_bundle(out_dir: str, wasm_path: str, std_dir: str, jobs: u32) (i32, String) {
    let play_dir = join_path(out_dir, "play");
    if pfs::mkdir_all(&play_dir).is_err() {
        eprintln("doc: failed to create playground directory '{}'", &play_dir);
        return 1, String::new();
    }
    let (ok, wasm_bytes) = read_file_bytes(wasm_path);
    if !ok || wasm_bytes.len() == 0 {
        eprintln("doc: failed to read wasm compiler '{}'", wasm_path);
        return 1, String::new();
    }
    let dst_wasm = join_path(&play_dir, "super-c.wasm");
    let wslice = unsafe Slice::<u8> { ptr: wasm_bytes.as_ptr(), len: wasm_bytes.len() };
    if pfs::publish(&dst_wasm, wslice).is_err() {
        eprintln("doc: failed to write '{}'", &dst_wasm);
        return 1, String::new();
    }

    let mut pairs = Vector::<(String, String)>::new();
    if std_dir.len() != 0 {
        let _ = collect_spc_tree(std_dir, "std", &mut pairs);
        let parent = loader::dirname_of(std_dir);
        if parent.len() != 0 {
            let ffi_dir = join_path(parent, "ffi");
            if pfs::stat(&ffi_dir).is_ok() {
                let _ = collect_spc_tree(&ffi_dir, "ffi", &mut pairs);
            }
        }
    }
    // Sort deterministically by virtual path across both `std/` and `ffi/`.
    for i in 1..pairs.len() {
        let mut j = i;
        while j > 0 && pairs.at(j).0.as_str() < pairs.at(j - 1).0.as_str() {
            let tmp = (pairs.at(j).0.clone(), pairs.at(j).1.clone());
            pairs[j] = (pairs.at(j - 1).0.clone(), pairs.at(j - 1).1.clone());
            pairs[j - 1] = tmp;
            j -= 1;
        }
    }

    let mut bundle = String::with_capacity(65536);
    bundle.push_byte(b'{');
    let mut written: usize = 0;
    for i in 0..pairs.len() {
        let (vpath, dpath) = (pairs.at(i).0.as_str(), pairs.at(i).1.as_str());
        let src = switch loader::read_file(dpath) {
            Some(s) => s,
            None => {
                continue;
            },
        };
        if written != 0 {
            bundle.push_byte(b',');
        }
        push_json_str(&mut bundle, vpath);
        bundle.push_byte(b':');
        push_json_str(&mut bundle, &src);
        written += 1;
    }
    bundle.push_str("}\n");

    let dst_std = join_path(&play_dir, "std-bundle.json");
    if pfs::publish(&dst_std, ast::str_bytes(&bundle)).is_err() {
        eprintln("doc: failed to write '{}'", &dst_std);
        return 1, String::new();
    }

    let is_real_wasm = wasm_bytes.len() >= 4 && wasm_bytes[0] == 0x00 && wasm_bytes[1] == 0x61 && wasm_bytes[2] == 0x73 && wasm_bytes[3] == 0x6d;
    let mut cache_files: usize = 0;
    let mut has_examples_lsp = false;
    if is_real_wasm {
        let (cf, hl) = stage_wasm_warm(&play_dir, std_dir, jobs, wslice, &bundle);
        cache_files = cf;
        has_examples_lsp = hl;
    }
    let wasm_h = hash_bytes32(wslice);
    let std_h = hash_bytes32(ast::str_bytes(&bundle));
    let cache_h = if cache_files != 0 {
        let tuc = dutil::tuc_id();
        let tuc32 = (tuc ^ tuc >> 32) as u32;
        (wasm_h ^ std_h).wrapping_mul(16777619u32) ^ tuc32 ^ cache_files as u32
    } else {
        0u32
    };
    let bundle_h = wasm_h ^ std_h.wrapping_mul(2654435761u32) ^ cache_h.wrapping_mul(2246822519u32);
    let worker_url = worker_asset_url(bundle_h);

    let mut wasm_url = String::with_capacity(32);
    push_versioned_url(&mut wasm_url, "play/super-c.wasm", wasm_h);
    let mut std_url = String::with_capacity(36);
    push_versioned_url(&mut std_url, "play/std-bundle.json", std_h);

    let mut man = String::from_str("{\"bundled\":true,\"wasm\":");
    push_json_str(&mut man, &wasm_url);
    man.push_str(",\"std\":");
    push_json_str(&mut man, &std_url);
    man.push_str(",\"worker\":");
    push_json_str(&mut man, &worker_url);
    man.push_str(",\"stdFiles\":");
    man.push_u64(written as u64);
    if cache_files != 0 {
        let mut cache_url = String::with_capacity(40);
        push_versioned_url(&mut cache_url, "play/cache-bundle.json", cache_h);
        man.push_str(",\"cache\":");
        push_json_str(&mut man, &cache_url);
        man.push_str(",\"cacheFiles\":");
        man.push_u64(cache_files as u64);
    }
    if has_examples_lsp {
        man.push_str(",\"examplesLsp\":\"play/examples-lsp.json\"");
    }
    man.push_str("}\n");
    let dst_man = join_path(&play_dir, "manifest.json");
    if pfs::publish(&dst_man, ast::str_bytes(&man)).is_err() {
        eprintln("doc: failed to write '{}'", &dst_man);
        return 1, String::new();
    }
    return 0, worker_url;
}

/// Render the main `<main>` workspace markup for `play.html`.
pub(package) fn play_main_html(has_wasm: bool, worker_url: str) String {
    let mut out = String::with_capacity(4096);
    out.push_str("<main class=\"play-shell\" id=\"top\" data-bundled=\"");
    if has_wasm {
        out.push_str("true");
    } else {
        out.push_str("false");
    }
    out.push_str("\" data-worker=\"");
    if worker_url.len() != 0 {
        out.push_str(worker_url);
    } else {
        let wurl = worker_asset_url(0);
        out.push_string(&wurl);
    }
    out.push_str("\">\n");
    out.push_str(
        M"(<div class="play-toolbar">
  <div class="play-toolbar-left">
    <h1 class="play-title">Playground</h1>
    <select id="play-example" class="play-select" aria-label="Choose example">
      <option value="hello">Hello World</option>
      <option value="ownership">Ownership &amp; Pattern Matching</option>
      <option value="contracts">Proved Contracts</option>
      <option value="simd">Portable SIMD</option>
      <option value="collections">Collections &amp; Sorting</option>
    </select>
  </div>
  <div class="play-toolbar-actions">
    <button id="btn-run" class="btn btn-primary" type="button" title="Compile to WebAssembly and execute - Ctrl/Cmd+Enter">Run</button>
    <button id="btn-test" class="btn" type="button" hidden title="Compile and run @test functions">Test</button>
    <button id="btn-bench" class="btn" type="button" hidden title="Compile and run @bench functions">Bench</button>
    <button id="btn-inspect" class="btn" type="button" title="Inspect LIR, optimized LIR, and machine code">Inspect</button>
    <button id="btn-check" class="btn" type="button" title="Typecheck, borrowcheck, and verify proofs">Check</button>
    <button id="btn-lint" class="btn" type="button" title="Run lint checks including --const and --proofs">Lint</button>
    <button id="btn-hotspot" class="btn" type="button" title="Run static complexity and call-chain analysis">Hotspot</button>
    <button id="btn-download-c" class="btn" type="button" title="Emit portable C11 sources and download .tar archive">Download C11</button>
    <button id="btn-fmt" class="btn" type="button" title="Format source with super-c fmt">Format</button>
    <button id="btn-share" class="btn" type="button" title="Copy shareable URL">Share</button>
    <button id="btn-reset" class="btn" type="button" title="Reset current example">Reset</button>
  </div>
</div>
<div id="play-banner" class="play-banner" hidden></div>
<div class="play-workspace">
  <section class="play-pane play-editor-pane">
    <div class="play-pane-head">
      <div class="play-pane-title-group">
        <span class="play-pane-label">main.spc</span>
        <button id="play-lsp-badge" class="play-lsp-badge" type="button" title="Live Language Server diagnostics">LSP</button>
        <button id="btn-hints" class="play-mini-btn active" type="button" title="Toggle inline type hints">Hints</button>
      </div>
      <span id="play-status" class="play-status">Initializing Wasm compiler...</span>
    </div>
    <div id="play-editor-wrap" class="play-editor-wrap">
      <div id="play-gutter" class="play-gutter" aria-hidden="true">1</div>
      <div id="play-editor-stage" class="play-editor-stage">
        <div id="play-surface" class="play-surface">
          <div id="play-sel-layer" class="play-sel-layer" aria-hidden="true"></div>
          <div id="play-highlight" class="play-highlight" aria-hidden="true"></div>
          <div id="play-caret" class="play-caret" hidden aria-hidden="true"></div>
          <textarea id="play-code" class="play-code-input" wrap="off" spellcheck="false" autocomplete="off" autocorrect="off" autocapitalize="off" aria-label="Super-C source code"></textarea>
        </div>
      </div>
      <div id="play-hover" class="play-popover play-hover" hidden></div>
      <div id="play-sig" class="play-popover play-sig" hidden></div>
      <div id="play-complete" class="play-popover play-complete" hidden role="listbox" aria-label="Completions"></div>
    </div>
  </section>
  <section class="play-pane play-output-pane">
    <div class="play-pane-head">
      <div class="play-tabs" role="tablist">
        <button class="play-tab active" type="button" data-tab="output" role="tab" aria-selected="true">Output</button>
        <button class="play-tab" type="button" data-tab="problems" role="tab" aria-selected="false">Problems <span id="play-prob-count" class="play-prob-count">0</span></button>
        <button class="play-tab" type="button" data-tab="hotspot" role="tab" aria-selected="false">Hotspot</button>
        <button class="play-tab" type="button" data-tab="inspect" role="tab" aria-selected="false">Inspect</button>
      </div>
      <span id="play-metrics" class="play-metrics"></span>
    </div>
    <pre id="play-output" class="play-output">Ready. Press Run (Cmd/Ctrl+Enter) to compile and execute in your browser via WebAssembly.</pre>
    <div id="play-problems" class="play-problems" hidden><div class="play-prob-empty">No diagnostics.</div></div>
    <pre id="play-hotspot" class="play-output play-hotspot" hidden>Click "Hotspot" to run static complexity and call-chain analysis.</pre>
    <div id="play-inspect" class="play-inspect-panel" hidden>
      <div class="play-inspect-bar">
        <div class="play-stage-group" role="tablist" aria-label="Inspection stage">
          <button class="play-stage-btn active" type="button" data-stage="asm" role="tab" aria-selected="true">Assembly</button>
          <button class="play-stage-btn" type="button" data-stage="optlir" role="tab" aria-selected="false">Opt LIR</button>
          <button class="play-stage-btn" type="button" data-stage="lir" role="tab" aria-selected="false">LIR</button>
        </div>
        <select id="play-target" class="play-select play-select-sm" aria-label="Inspection target and architecture">
          <option value="linux:x86_64">Linux (x86_64)</option>
          <option value="linux:aarch64">Linux (ARM64)</option>
          <option value="macos:aarch64">macOS (ARM64)</option>
          <option value="windows:x86_64">Windows (x86_64)</option>
          <option value="wasm:wasm32">WASI (Wasm32)</option>
        </select>
        <select id="play-profile" class="play-select play-select-sm" aria-label="Build profile">
          <option value="release" selected>Release</option>
          <option value="debug">Debug</option>
          <option value="bench">Bench</option>
          <option value="test">Test</option>
          <option value="custom">Custom flags</option>
        </select>
        <input id="play-flags" class="play-flags-input" type="text" value="-O2" spellcheck="false" autocomplete="off" placeholder="-O2 -march=x86-64-v3 -fno-vectorize" aria-label="Inspect compiler flags" hidden>
      </div>
      <div id="play-inspect-body" class="play-inspect"><div class="play-inspect-empty">Click "Inspect" to view LIR, optimized LIR, and machine code.</div></div>
    </div>
    <div id="play-local-loader" class="play-local-loader" hidden>
      <p><strong>Compiler bundle not staged yet.</strong> Build and attach <code>super-c.wasm</code> to enable zero-server execution:</p>
      <pre class="code-block"><code>./super-c build --target=wasm --profile=release -o build/wasm/super-c.wasm
./super-c doc --wasm=build/wasm/super-c.wasm</code></pre>
      <p class="play-local-hint">Or load a local <code>super-c.wasm</code> and <code>std-bundle.json</code> directly into this tab:</p>
      <div class="play-local-inputs">
        <label class="btn">Select super-c.wasm <input id="pick-wasm" type="file" accept=".wasm" hidden></label>
        <label class="btn">Select std-bundle.json <input id="pick-std" type="file" accept=".json" hidden></label>
      </div>
    </div>
  </section>
</div>
</main>
)",
    );
    return out;
}

/// Return the browser controller JavaScript emitted as `play.js`.
pub(package) const fn play_js() str<'static> {
    return M"((function () {
  var EXAMPLES = {
    hello: [
      '// Super-C running natively inside your browser via WebAssembly.',
      'pub fn main() i32 {',
      '    let name = "Super-C";',
      '    println("Hello from {} in WebAssembly!", name);',
      '    let mut sum: i64 = 0;',
      '    for i in 1..=10 {',
      '        sum += i;',
      '    }',
      '    println("Sum 1..=10 = {}", sum);',
      '    return 0;',
      '}',
      ''
    ].join('\n'),
    ownership: [
      '// Owned structs, methods, enums, and exhaustive pattern matching.',
      'enum Shape {',
      '    Circle(f64),',
      '    Rect { w: f64, h: f64 },',
      '}',
      '',
      'extend Shape {',
      '    fn area(self: &Shape) f64 {',
      '        return switch *self {',
      '            Shape::Circle(r) => 3.141592653589793 * r * r,',
      '            Shape::Rect { w, h } => w * h,',
      '        };',
      '    }',
      '}',
      '',
      'pub fn main() i32 {',
      '    let shapes = [Shape::Circle(3.0), Shape::Rect { w: 4.0, h: 6.0 }];',
      '    let mut total: f64 = 0.0;',
      '    for i in 0..2usize {',
      '        let a = shapes[i].area();',
      '        println("shape {} area = {:.2}", i, a);',
      '        total += a;',
      '    }',
      '    println("total area = {:.2}", total);',
      '    return 0;',
      '}',
      ''
    ].join('\n'),
    contracts: [
      '// Compile-time proved contracts: requires, ensures, and loop invariants.',
      'fn clamp(x: i64, lo: i64, hi: i64) i64',
      '    requires lo <= hi',
      '    ensures |r| r >= lo && r <= hi',
      '{',
      '    if x < lo {',
      '        return lo;',
      '    }',
      '    if x > hi {',
      '        return hi;',
      '    }',
      '    return x;',
      '}',
      '',
      'fn triangle(n: i64) i64',
      '    requires n >= 0 && n <= 1000',
      '    ensures |r| r >= 0',
      '{',
      '    let mut acc: i64 = 0;',
      '    let mut i: i64 = 0;',
      '    while i <= n',
      '        invariant i >= 0 && i <= n + 1 && acc >= 0 && acc <= i * 1000',
      '    {',
      '        acc += i;',
      '        i += 1;',
      '    }',
      '    return acc;',
      '}',
      '',
      'pub fn main() i32 {',
      '    println("clamp(42, 0, 10) = {}", clamp(42, 0, 10));',
      '    println("triangle(100) = {}", triangle(100));',
      '    return 0;',
      '}',
      ''
    ].join('\n'),
    simd: [
      '// Portable SIMD vectors lowered directly to WebAssembly v128 instructions.',
      'import std::simd;',
      '',
      'pub fn main() i32 {',
      '    let a: f32x4 = [1.0, 2.0, 3.0, 4.0];',
      '    let b: f32x4 = [10.0, 20.0, 30.0, 40.0];',
      '    let prod = a * b;',
      '    let dot = simd::reduce_add_ordered(prod);',
      '    println("a * b = [{}, {}, {}, {}]", prod[0], prod[1], prod[2], prod[3]);',
      '    println("dot(a, b) = {}", dot);',
      '    return 0;',
      '}',
      ''
    ].join('\n'),
    collections: [
      '// Owned dynamic Vector and String from the Super-C standard library.',
      'pub fn main() i32 {',
      '    let mut nums = Vector::<i64>::new();',
      '    for x in [42, 7, 19, 3, 25, 11] {',
      '        nums.push(x);',
      '    }',
      '    // Simple insertion sort in place.',
      '    for i in 1..nums.len() {',
      '        let key = nums[i];',
      '        let mut j = i;',
      '        while j > 0 && nums[j - 1] > key {',
      '            nums[j] = nums[j - 1];',
      '            j -= 1;',
      '        }',
      '        nums[j] = key;',
      '    }',
      '    let mut line = String::from_str("sorted:");',
      '    for i in 0..nums.len() {',
      '        line.format_into(" {}", nums[i]);',
      '    }',
      '    println("{}", line.as_str());',
      '    return 0;',
      '}',
      ''
    ].join('\n')
  };

  var cachedExampleSnapshots = null;
  var activeUnmount = null;

  function mountPlay() {
  var shell = document.querySelector('.play-shell');
  var editorWrap = document.getElementById('play-editor-wrap');
  var editorStage = document.getElementById('play-editor-stage');
  var surfaceEl = document.getElementById('play-surface');
  var selLayerEl = document.getElementById('play-sel-layer');
  var caretEl = document.getElementById('play-caret');
  var codeEl = document.getElementById('play-code');
  var highlightEl = document.getElementById('play-highlight');
  var gutterEl = document.getElementById('play-gutter');
  var outputEl = document.getElementById('play-output');
  var problemsEl = document.getElementById('play-problems');
  var probCountEl = document.getElementById('play-prob-count');
  var hotspotEl = document.getElementById('play-hotspot');
  var inspectPanelEl = document.getElementById('play-inspect');
  var inspectBodyEl = document.getElementById('play-inspect-body');
  var stageBtns = document.querySelectorAll('.play-stage-btn');
  var statusEl = document.getElementById('play-status');
  var lspBadgeEl = document.getElementById('play-lsp-badge');
  var btnHints = document.getElementById('btn-hints');
  var hoverEl = document.getElementById('play-hover');
  var sigEl = document.getElementById('play-sig');
  var compEl = document.getElementById('play-complete');
  var metricsEl = document.getElementById('play-metrics');
  var bannerEl = document.getElementById('play-banner');
  var loaderEl = document.getElementById('play-local-loader');
  var exampleEl = document.getElementById('play-example');
  var targetEl = document.getElementById('play-target');
  var profileEl = document.getElementById('play-profile');
  var flagsEl = document.getElementById('play-flags');
  var btnRun = document.getElementById('btn-run');
  var btnTest = document.getElementById('btn-test');
  var btnBench = document.getElementById('btn-bench');
  var btnInspect = document.getElementById('btn-inspect');
  var btnCheck = document.getElementById('btn-check');
  var btnLint = document.getElementById('btn-lint');
  var btnHotspot = document.getElementById('btn-hotspot');
  var btnDownloadC = document.getElementById('btn-download-c');
  var btnFmt = document.getElementById('btn-fmt');
  var btnShare = document.getElementById('btn-share');
  var btnReset = document.getElementById('btn-reset');
  var pickWasm = document.getElementById('pick-wasm');
  var pickStd = document.getElementById('pick-std');
  var tabs = document.querySelectorAll('.play-tab');
  if (!shell || !codeEl) return null;

  var mounted = true;
  var globalCleanups = [];
  function addGlobal(target, type, fn, opts) {
    target.addEventListener(type, fn, opts);
    globalCleanups.push([target, type, fn, opts]);
  }

  var SC_CODE = window.__SC_CODE__;
  var COMP_KINDS = {
    1: { tag: 'T', cls: '' },
    2: { tag: 'm', cls: 'comp-kind-fn' },
    3: { tag: 'f', cls: 'comp-kind-fn' },
    4: { tag: 'c', cls: 'comp-kind-fn' },
    5: { tag: 'p', cls: 'comp-kind-var' },
    6: { tag: 'v', cls: 'comp-kind-var' },
    7: { tag: 'S', cls: 'comp-kind-type' },
    8: { tag: 'I', cls: 'comp-kind-type' },
    9: { tag: 'M', cls: 'comp-kind-mod' },
    10: { tag: 'p', cls: 'comp-kind-var' },
    12: { tag: 'V', cls: 'comp-kind-var' },
    13: { tag: 'E', cls: 'comp-kind-type' },
    14: { tag: 'k', cls: 'comp-kind-kw' },
    15: { tag: '@', cls: 'comp-kind-attr' },
    20: { tag: 'e', cls: 'comp-kind-type' },
    21: { tag: 'C', cls: 'comp-kind-var' },
    22: { tag: 'S', cls: 'comp-kind-type' },
    25: { tag: 'T', cls: 'comp-kind-type' }
  };

  var worker = null;
  var workerPort = null;
  var workerHandle = null;
  var exampleSnapshots = cachedExampleSnapshots;
  var ready = false;
  var busy = false;
  var reqId = 0;
  var activeTab = 'output';
  var activeInspectStage = 'asm';
  var lastOutputMode = 'run';
  var inspectData = null;
  var inspectKey = '';
  var hotspotKey = '';
  var pendingTabAction = '';
  var inspectColorMap = {};
  var gbHoverLine = 0;
  var lspVersion = 0;
  var lspSyncTimer = null;
  var hoverTimer = null;
  var hoverHideTimer = null;
  var hoverPointerInside = false;
  var lastHoverReqId = 0;
  var lastHoverCoord = null;
  var compTimer = null;
  var lastCompReqId = 0;
  var lastSigReqId = 0;
  var lastDefReqId = 0;
  var lastFmtReqId = 0;
  var showHints = true;
  var lspReady = false;
  var warmedOnce = false;
  var currentDiags = [];
  var currentSemTokens = [];
  var currentHints = [];
  var lastSyncedCode = '';
  var compRawItems = [];
  var compItems = [];
  var compSel = 0;
  var compStartOff = 0;
  var compLine = -1;
  var compTriggerCtx = '';
  var compListEl = null;
  var compDocEl = null;
  var compRowEls = [];
  var lastCompMouseX = -1;
  var lastCompMouseY = -1;
  var suppressNextContextMenu = false;
  var undoStack = [];
  var redoStack = [];
  var lastUndoTs = 0;
  var undoApplying = false;
  var charMetrics = null;
  var lineHintLayout = {};
  var activeGutterLine = -1;
  var caretTypingTimer = null;
  var dragState = null;
  var ctrlKeyDown = false;
  var ctrlHoverLink = null;
  var localWasmBuf = null;
  var localStdJson = null;

  function escHtml(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  function setStatus(text, cls) {
    statusEl.textContent = text;
    statusEl.className = 'play-status' + (cls ? ' ' + cls : '');
  }

  function setLspBadge(text, cls) {
    if (!lspBadgeEl) return;
    lspBadgeEl.textContent = text;
    lspBadgeEl.className = 'play-lsp-badge' + (cls ? ' ' + cls : '');
  }

  function showBanner(msg) {
    if (!msg) { bannerEl.hidden = true; bannerEl.textContent = ''; return; }
    bannerEl.textContent = msg;
    bannerEl.hidden = false;
  }

  function setBusy(v) {
    busy = v;
    btnRun.disabled = v || !ready;
    if (btnTest) btnTest.disabled = v || !ready;
    if (btnBench) btnBench.disabled = v || !ready;
    if (btnInspect) btnInspect.disabled = v || !ready;
    btnCheck.disabled = v || !ready;
    if (btnLint) btnLint.disabled = v || !ready;
    if (btnHotspot) btnHotspot.disabled = v || !ready;
    if (btnDownloadC) btnDownloadC.disabled = v || !ready;
    btnFmt.disabled = v || !ready;
    if (!v && ready && pendingTabAction) {
      var act = pendingTabAction;
      pendingTabAction = '';
      if (act === 'inspect' && activeTab === 'inspect' && (!inspectData || inspectKey !== currentInspectKey())) {
        runAction('inspect');
      } else if (act === 'hotspot' && activeTab === 'hotspot' && hotspotKey !== codeEl.value) {
        runAction('hotspot');
      }
    }
  }

  function parseCompilerFlags(raw) {
    var s = String(raw || '').trim();
    if (!s) return [];
    var out = [];
    var cur = '';
    var q = '';
    for (var i = 0; i < s.length; i++) {
      var ch = s.charAt(i);
      if (q) {
        if (ch === q) q = '';
        else cur += ch;
      } else if (ch === '"' || ch === '\'') {
        q = ch;
      } else if (/\s/.test(ch)) {
        if (cur) { out.push(cur); cur = ''; }
      } else {
        cur += ch;
      }
    }
    if (cur) out.push(cur);
    return out;
  }

  function detectHostTarget() {
    var ua = (navigator && navigator.userAgent) ? String(navigator.userAgent) : '';
    var plat = (navigator && navigator.userAgentData && navigator.userAgentData.platform)
      ? String(navigator.userAgentData.platform)
      : ((navigator && navigator.platform) ? String(navigator.platform) : '');
    var lowPlat = plat.toLowerCase();
    var lowUa = ua.toLowerCase();
    var os = 'linux';
    if (lowPlat.indexOf('mac') >= 0 || /macintosh|mac os x|iphone|ipad|ipod/.test(lowUa)) {
      os = 'macos';
    } else if (lowPlat.indexOf('win') >= 0 || /windows/.test(lowUa)) {
      os = 'windows';
    } else if (lowPlat.indexOf('linux') >= 0 || lowPlat.indexOf('android') >= 0 || /linux|android|cros/.test(lowUa)) {
      os = 'linux';
    }
    var arch = 'x86_64';
    if (os === 'macos') {
      arch = 'aarch64';
    } else if (os === 'windows') {
      arch = 'x86_64';
    } else if (/aarch64|arm64|armv8|armv9/.test(lowUa) || /aarch64|arm64|arm/.test(lowPlat)) {
      arch = 'aarch64';
    }
    return { target: os, arch: arch };
  }

  var userPickedTarget = false;
  function applyDetectedTarget() {
    if (!targetEl) return;
    var det = detectHostTarget();
    var setIfValid = function (os, arch) {
      if (userPickedTarget || !targetEl) return;
      var val = os + ':' + arch;
      for (var i = 0; i < targetEl.options.length; i++) {
        if (targetEl.options[i].value === val) {
          if (targetEl.value !== val) {
            targetEl.value = val;
            if (activeTab === 'inspect' && ready && !busy) {
              runAction('inspect');
            }
          }
          return;
        }
      }
    };
    setIfValid(det.target, det.arch);
    try {
      if (navigator && navigator.userAgentData && typeof navigator.userAgentData.getHighEntropyValues === 'function') {
        navigator.userAgentData.getHighEntropyValues(['architecture']).then(function (hv) {
          var a = String((hv && hv.architecture) || '').toLowerCase();
          if (a === 'arm') setIfValid(det.target, 'aarch64');
          else if (a === 'x86') setIfValid(det.target, 'x86_64');
        }).catch(function () {});
      }
    } catch (_) {}
  }

  function getCompilerOpts() {
    var tv = targetEl ? String(targetEl.value || 'linux:x86_64') : 'linux:x86_64';
    var parts = tv.split(':');
    var target = parts[0] || 'linux';
    var arch = parts[1] || 'x86_64';
    var profile = profileEl ? String(profileEl.value || 'release') : 'release';
    var flags = profile === 'custom'
      ? parseCompilerFlags(flagsEl ? flagsEl.value : '-O2')
      : ['--profile=' + profile];
    return { target: target, arch: arch, profile: profile, flags: flags };
  }

  function syncProfileControls() {
    if (!flagsEl || !profileEl) return;
    flagsEl.hidden = profileEl.value !== 'custom';
  }

  function isInspectTab(name) {
    return name === 'inspect';
  }

  function currentInspectKey() {
    var o = getCompilerOpts();
    return codeEl.value + '\0' + o.target + ':' + o.arch + '\0' + o.flags.join(' ');
  }

  function highlightInspectLine(line, kind) {
    return SC_CODE.highlightInspectLine(line, kind);
  }

  function buildInspectColorMap(stage) {
    var map = {};
    var nextBand = 0;
    var seen = [];
    if (stage && Array.isArray(stage.lines)) {
      for (var i = 0; i < stage.lines.length; i++) {
        var ln = stage.lines[i] | 0;
        if (ln > 0 && map[ln] === undefined) {
          map[ln] = -1;
          seen.push(ln);
        }
      }
    }
    seen.sort(function (a, b) { return a - b; });
    for (var j = 0; j < seen.length; j++) {
      map[seen[j]] = nextBand % 8;
      nextBand += 1;
    }
    return map;
  }

  function renderInspectStage(el, stage, kind) {
    if (!el) return;
    var text = stage && typeof stage.text === 'string' ? stage.text : '';
    var linesMap = stage && Array.isArray(stage.lines) ? stage.lines : [];
    if (!text) {
      el.innerHTML = '<div class="play-inspect-empty">No user functions in output (add --std in Flags to include std).</div>';
      return;
    }
    var rows = text.split('\n');
    if (rows.length > 0 && rows[rows.length - 1] === '') rows.pop();
    var html = [];
    for (var i = 0; i < rows.length; i++) {
      var srcLn = i < linesMap.length ? (linesMap[i] | 0) : 0;
      var cls = 'ins-line';
      var attr = '';
      if (srcLn > 0) {
        var band = inspectColorMap[srcLn];
        if (band !== undefined) cls += ' gb-c' + band;
        attr = ' data-src-line="' + srcLn + '" title="Line ' + srcLn + '"';
      }
      html.push('<div class="' + cls + '"' + attr + '><span class="ins-ln">' + (i + 1) + '</span><span class="ins-code">' + highlightInspectLine(rows[i], kind) + '</span></div>');
    }
    el.innerHTML = html.join('');
  }

  function syncInspectHighlights(srcLine) {
    var active = srcLine | 0;
    if (!inspectBodyEl || (inspectPanelEl && inspectPanelEl.hidden)) return;
    var rows = inspectBodyEl.querySelectorAll('.ins-line[data-src-line]');
    for (var i = 0; i < rows.length; i++) {
      var ln = parseInt(rows[i].getAttribute('data-src-line'), 10) || 0;
      rows[i].classList.toggle('gb-active', active > 0 && ln === active);
    }
  }

  function setGbHoverLine(srcLine) {
    var next = srcLine | 0;
    if (next === gbHoverLine) return;
    gbHoverLine = next;
    syncInspectHighlights(gbHoverLine);
    renderCaretAndSelection(false);
  }

  function renderActiveInspectStage() {
    if (!inspectBodyEl || !inspectData) return;
    var stage = activeInspectStage === 'lir'
      ? inspectData.lir
      : activeInspectStage === 'optlir'
        ? inspectData.optLir
        : inspectData.asm;
    var kind = activeInspectStage === 'asm' ? 'asm' : 'lir';
    inspectColorMap = buildInspectColorMap(stage);
    renderInspectStage(inspectBodyEl, stage, kind);
    gbHoverLine = 0;
    renderCaretAndSelection(false);
  }

  function setInspectStage(stage) {
    activeInspectStage = stage;
    for (var i = 0; i < stageBtns.length; i++) {
      var on = stageBtns[i].getAttribute('data-stage') === stage;
      stageBtns[i].classList.toggle('active', on);
      stageBtns[i].setAttribute('aria-selected', on ? 'true' : 'false');
    }
    if (inspectData) renderActiveInspectStage();
  }

  function renderInspectResult(data) {
    inspectData = data;
    renderActiveInspectStage();
  }

  function buildTarArchive(files, rootDir) {
    var enc = new TextEncoder();
    var mtime = Math.floor(Date.now() / 1000).toString(8);
    while (mtime.length < 11) mtime = '0' + mtime;
    var chunks = [];
    var totalLen = 0;

    function writeAscii(buf, off, maxLen, str) {
      var bytes = enc.encode(str);
      var n = Math.min(bytes.length, maxLen);
      for (var i = 0; i < n; i++) buf[off + i] = bytes[i];
    }

    for (var i = 0; i < files.length; i++) {
      var rel = String(files[i].path || '').replace(/^\/+/, '');
      if (!rel) continue;
      var fullPath = rootDir ? (rootDir + '/' + rel) : rel;
      var data = enc.encode(String(files[i].text || ''));
      var hdr = new Uint8Array(512);
      var namePart = fullPath;
      var prefixPart = '';
      if (enc.encode(fullPath).length > 100) {
        var slash = fullPath.lastIndexOf('/');
        if (slash > 0) {
          prefixPart = fullPath.slice(0, slash);
          namePart = fullPath.slice(slash + 1);
        }
      }
      writeAscii(hdr, 0, 100, namePart);
      writeAscii(hdr, 100, 8, '0000644\0');
      writeAscii(hdr, 108, 8, '0000000\0');
      writeAscii(hdr, 116, 8, '0000000\0');
      var szOct = data.length.toString(8);
      while (szOct.length < 11) szOct = '0' + szOct;
      writeAscii(hdr, 124, 12, szOct + '\0');
      writeAscii(hdr, 136, 12, mtime + '\0');
      for (var c = 148; c < 156; c++) hdr[c] = 32;
      hdr[156] = 48;
      writeAscii(hdr, 257, 6, 'ustar\0');
      writeAscii(hdr, 263, 2, '00');
      if (prefixPart) writeAscii(hdr, 345, 155, prefixPart);
      var sum = 0;
      for (var b = 0; b < 512; b++) sum += hdr[b];
      var chk = sum.toString(8);
      while (chk.length < 6) chk = '0' + chk;
      writeAscii(hdr, 148, 8, chk + '\0 ');
      chunks.push(hdr);
      totalLen += 512;
      if (data.length > 0) {
        chunks.push(data);
        totalLen += data.length;
        var pad = (512 - (data.length % 512)) % 512;
        if (pad > 0) {
          chunks.push(new Uint8Array(pad));
          totalLen += pad;
        }
      }
    }
    chunks.push(new Uint8Array(1024));
    totalLen += 1024;
    var out = new Uint8Array(totalLen);
    var pos = 0;
    for (var j = 0; j < chunks.length; j++) {
      out.set(chunks[j], pos);
      pos += chunks[j].length;
    }
    return out;
  }

  function getCharMetrics() {
    if (charMetrics) return charMetrics;
    var cs = window.getComputedStyle(highlightEl || codeEl);
    var probe = document.createElement('span');
    probe.style.fontFamily = cs.fontFamily;
    probe.style.fontSize = cs.fontSize;
    probe.style.lineHeight = cs.lineHeight;
    probe.style.letterSpacing = cs.letterSpacing;
    probe.style.fontVariantLigatures = 'none';
    probe.style.position = 'fixed';
    probe.style.visibility = 'hidden';
    probe.style.whiteSpace = 'pre';
    probe.textContent = 'MMMMMMMMMM';
    document.body.appendChild(probe);
    var rect = probe.getBoundingClientRect();
    document.body.removeChild(probe);
    var lh = parseFloat(cs.lineHeight);
    if (!lh || isNaN(lh)) lh = rect.height || 22;
    charMetrics = {
      cw: rect.width / 10 || 8.1,
      lh: lh,
      padTop: parseFloat(cs.paddingTop) || 14,
      padLeft: parseFloat(cs.paddingLeft) || 16
    };
    return charMetrics;
  }

  function visualCol(line, col) {
    var vc = 0;
    var lim = Math.min(Math.max(0, col), line.length);
    for (var i = 0; i < lim; i++) {
      if (line.charCodeAt(i) === 9) vc += 4 - (vc % 4);
      else vc += 1;
    }
    return vc;
  }

  function charColFromVisual(line, targetVc, round) {
    if (targetVc <= 0) return 0;
    var vc = 0;
    for (var i = 0; i < line.length; i++) {
      var step = line.charCodeAt(i) === 9 ? (4 - (vc % 4)) : 1;
      if (targetVc < vc + step) {
        if (round && (targetVc - vc) >= step * 0.5) return i + 1;
        return i;
      }
      vc += step;
    }
    return line.length;
  }

  function offsetToPos(text, off) {
    var line = 0;
    var col = 0;
    var lim = Math.min(Math.max(0, off), text.length);
    for (var i = 0; i < lim; i++) {
      if (text.charCodeAt(i) === 10) {
        line += 1;
        col = 0;
      } else {
        col += 1;
      }
    }
    return { line: line, character: col };
  }

  function posToOffset(text, line, character) {
    var curLine = 0;
    var i = 0;
    while (i < text.length && curLine < line) {
      if (text.charCodeAt(i) === 10) curLine += 1;
      i += 1;
    }
    var lineEnd = text.indexOf('\n', i);
    if (lineEnd < 0) lineEnd = text.length;
    return Math.min(i + Math.max(0, character), lineEnd);
  }

  function posToSurfaceCoords(line, character, linesOpt) {
    var m = getCharMetrics();
    var lines = linesOpt || codeEl.value.split('\n');
    var lineText = lines[line] || '';
    var col = Math.max(0, Math.min(character, lineText.length));
    var extraX = 0;
    var hl = lineHintLayout[line];
    if (hl && hl.length) {
      for (var i = 0; i < hl.length; i++) {
        if (hl[i].col < col) extraX += hl[i].width;
        else break;
      }
    }
    var vc = visualCol(lineText, col);
    return {
      x: m.padLeft + vc * m.cw + extraX,
      y: m.padTop + line * m.lh,
      lh: m.lh
    };
  }

  function posToClientCoords(line, character) {
    var host = editorStage || highlightEl || codeEl;
    var rect = host.getBoundingClientRect();
    var sc = posToSurfaceCoords(line, character);
    return {
      x: rect.left + sc.x - host.scrollLeft,
      y: rect.top + sc.y - host.scrollTop,
      lh: sc.lh
    };
  }

  function clientToPos(clientX, clientY, clampForClick) {
    var host = editorStage || highlightEl || codeEl;
    var rect = host.getBoundingClientRect();
    var m = getCharMetrics();
    var relX = clientX - rect.left + host.scrollLeft - m.padLeft;
    var relY = clientY - rect.top + host.scrollTop - m.padTop;
    var lines = codeEl.value.split('\n');
    var line = Math.floor(relY / m.lh);
    if (clampForClick) {
      if (line < 0) line = 0;
      if (line >= lines.length) line = lines.length - 1;
    } else {
      if (relY < 0 || relX < 0 || line < 0 || line >= lines.length) return null;
    }
    var lineText = lines[line] || '';
    if (relX <= 0) return { line: line, character: 0 };
    var extra = 0;
    var hl = lineHintLayout[line];
    if (hl && hl.length) {
      for (var i = 0; i < hl.length; i++) {
        var h = hl[i];
        var hx = visualCol(lineText, h.col) * m.cw + extra;
        if (relX < hx) break;
        if (relX < hx + h.width) {
          if (!clampForClick) return null;
          return { line: line, character: Math.min(h.col, lineText.length) };
        }
        extra += h.width;
      }
    }
    var targetVc = (relX - extra) / m.cw;
    if (!clampForClick) {
      var maxVc = visualCol(lineText, lineText.length);
      if (targetVc > maxVc + 0.25) return null;
    }
    var col = charColFromVisual(lineText, targetVc, !!clampForClick);
    return { line: line, character: col };
  }

  function wordBoundsAt(lineText, col) {
    var len = lineText.length;
    if (len === 0) return { start: 0, end: 0 };
    var idx = Math.min(Math.max(0, col), len - 1);
    if (idx > 0 && !/[A-Za-z0-9_]/.test(lineText.charAt(idx)) && /[A-Za-z0-9_]/.test(lineText.charAt(idx - 1))) {
      idx -= 1;
    }
    var ch = lineText.charAt(idx);
    var re = /[A-Za-z0-9_]/.test(ch) ? /[A-Za-z0-9_]/ : (/\s/.test(ch) ? /\s/ : /[^\sA-Za-z0-9_]/);
    var s = idx;
    var e = idx + 1;
    while (s > 0 && re.test(lineText.charAt(s - 1))) s -= 1;
    while (e < len && re.test(lineText.charAt(e))) e += 1;
    return { start: s, end: e };
  }

  function measureInlayHints() {
    lineHintLayout = {};
    if (!highlightEl) return;
    var slots = highlightEl.querySelectorAll('.inlay-slot');
    if (!slots || !slots.length) return;
    var m = getCharMetrics();
    for (var i = 0; i < slots.length; i++) {
      var slot = slots[i];
      var ln = parseInt(slot.getAttribute('data-line'), 10);
      var col = parseInt(slot.getAttribute('data-col'), 10);
      if (isNaN(ln) || isNaN(col)) continue;
      var w = 0;
      if (slot.getBoundingClientRect) w = slot.getBoundingClientRect().width;
      if (!w) w = slot.offsetWidth || ((slot.textContent || '').length * m.cw * 0.88 + 14);
      if (!lineHintLayout[ln]) lineHintLayout[ln] = [];
      lineHintLayout[ln].push({ col: col, width: w });
    }
    for (var k in lineHintLayout) {
      if (Object.prototype.hasOwnProperty.call(lineHintLayout, k)) {
        lineHintLayout[k].sort(function (a, b) { return a.col - b.col; });
      }
    }
  }

  function hintLabelText(hint) {
    if (!hint) return '';
    if (typeof hint.label === 'string') return hint.label;
    if (Array.isArray(hint.label)) {
      var parts = [];
      for (var i = 0; i < hint.label.length; i++) {
        var p = hint.label[i];
        if (typeof p === 'string') parts.push(p);
        else if (p && typeof p.value === 'string') parts.push(p.value);
      }
      return parts.join('');
    }
    return '';
  }

  function markCaretTyping() {
    if (!caretEl) return;
    caretEl.classList.add('typing');
    if (caretTypingTimer) clearTimeout(caretTypingTimer);
    caretTypingTimer = setTimeout(function () {
      caretTypingTimer = null;
      if (caretEl) caretEl.classList.remove('typing');
    }, 520);
  }

  function updateActiveGutter(line) {
    if (!gutterEl) return;
    if (activeGutterLine >= 0 && gutterEl.children[activeGutterLine]) {
      gutterEl.children[activeGutterLine].classList.remove('gut-active');
    }
    activeGutterLine = line;
    if (line >= 0 && gutterEl.children[line]) {
      gutterEl.children[line].classList.add('gut-active');
    }
  }

  function renderCaretAndSelection(keepSolid) {
    var text = codeEl.value;
    var lines = text.split('\n');
    var sOff = codeEl.selectionStart || 0;
    var eOff = codeEl.selectionEnd || 0;
    var caretOff = (codeEl.selectionDirection === 'backward') ? sOff : eOff;
    var caretPos = offsetToPos(text, caretOff);
    var caretPt = posToSurfaceCoords(caretPos.line, caretPos.character, lines);
    var isFocused = document.activeElement === codeEl;
    if (editorStage) editorStage.classList.toggle('focused', isFocused);
    updateActiveGutter(caretPos.line);

    if (selLayerEl) {
      var html = [];
      if (isInspectTab(activeTab) && inspectData) {
        var activeSrcLine = gbHoverLine > 0 ? gbHoverLine : (caretPos.line + 1);
        var mGb = getCharMetrics();
        for (var lnGb = 0; lnGb < lines.length; lnGb++) {
          var bandGb = inspectColorMap[lnGb + 1];
          if (bandGb !== undefined) {
            var topGb = mGb.padTop + lnGb * mGb.lh;
            var clsGb = 'ed-gb-band gb-c' + bandGb + ((lnGb + 1) === activeSrcLine ? ' gb-active' : '');
            html.push('<div class="' + clsGb + '" style="top:' + topGb + 'px"></div>');
          }
        }
        if (gbHoverLine === 0) syncInspectHighlights(caretPos.line + 1);
      }
      html.push('<div class="ed-active-line" style="top:' + caretPt.y + 'px"></div>');
      if (eOff > sOff) {
        var sp = offsetToPos(text, sOff);
        var ep = offsetToPos(text, eOff);
        var m = getCharMetrics();
        for (var ln = sp.line; ln <= ep.line; ln++) {
          var c0 = ln === sp.line ? sp.character : 0;
          var c1 = ln === ep.line ? ep.character : (lines[ln] || '').length;
          var p0 = posToSurfaceCoords(ln, c0, lines);
          var p1 = posToSurfaceCoords(ln, c1, lines);
          var w = Math.max(0, p1.x - p0.x);
          if (ln < ep.line) w += m.cw * 0.65;
          if (w < 2 && ln < ep.line) w = m.cw * 0.65;
          if (w > 0) {
            html.push('<div class="ed-sel" style="left:' + p0.x + 'px;top:' + p0.y + 'px;width:' + w + 'px"></div>');
          }
        }
      }
      if (ctrlKeyDown && ctrlHoverLink) {
        var lp0 = posToSurfaceCoords(ctrlHoverLink.line, ctrlHoverLink.start, lines);
        var lp1 = posToSurfaceCoords(ctrlHoverLink.line, ctrlHoverLink.end, lines);
        var lw = Math.max(4, lp1.x - lp0.x);
        html.push('<div class="ed-def-link" style="left:' + lp0.x + 'px;top:' + lp0.y + 'px;width:' + lw + 'px"></div>');
      }
      selLayerEl.innerHTML = html.join('');
    }

    if (caretEl) {
      caretEl.style.left = Math.round(caretPt.x) + 'px';
      caretEl.style.top = Math.round(caretPt.y) + 'px';
      caretEl.hidden = !isFocused;
      if (keepSolid && isFocused) markCaretTyping();
    }

    codeEl.style.left = Math.round(caretPt.x) + 'px';
    codeEl.style.top = Math.round(caretPt.y) + 'px';
  }

  function ensureCaretVisible() {
    if (!editorStage) return;
    var text = codeEl.value;
    var caretOff = (codeEl.selectionDirection === 'backward') ? (codeEl.selectionStart || 0) : (codeEl.selectionEnd || 0);
    var caretPos = offsetToPos(text, caretOff);
    var pt = posToSurfaceCoords(caretPos.line, caretPos.character);
    var m = getCharMetrics();
    var padV = m.lh * 1.5;
    var padH = m.cw * 4;
    if (pt.y < editorStage.scrollTop + m.padTop) {
      editorStage.scrollTop = Math.max(0, pt.y - m.padTop);
    } else if (pt.y + m.lh > editorStage.scrollTop + editorStage.clientHeight - 8) {
      editorStage.scrollTop = Math.max(0, pt.y + m.lh - editorStage.clientHeight + padV);
    }
    if (pt.x < editorStage.scrollLeft + m.padLeft) {
      editorStage.scrollLeft = Math.max(0, pt.x - m.padLeft - padH);
    } else if (pt.x > editorStage.scrollLeft + editorStage.clientWidth - padH) {
      editorStage.scrollLeft = Math.max(0, pt.x - editorStage.clientWidth + padH);
    }
    syncScroll();
  }

  function renderEditorOverlay() {
    var text = codeEl.value;
    var lines = text.split('\n');
    var diagByLine = {};
    var lineSev = {};
    for (var di = 0; di < currentDiags.length; di++) {
      var d = currentDiags[di];
      if (!d || !d.range || !d.range.start) continue;
      var sl = d.range.start.line;
      var sc = d.range.start.character;
      var el = d.range.end ? d.range.end.line : sl;
      var ec = d.range.end ? d.range.end.character : sc + 1;
      var sev = d.severity || 1;
      if (!lineSev[sl] || sev < lineSev[sl]) lineSev[sl] = sev;
      for (var ln = sl; ln <= Math.min(el, lines.length - 1); ln++) {
        if (!diagByLine[ln]) diagByLine[ln] = [];
        var segS = ln === sl ? sc : 0;
        var segE = ln === el ? ec : lines[ln].length;
        if (segE <= segS) segE = Math.min(lines[ln].length, segS + 1);
        diagByLine[ln].push({ start: segS, end: segE, sev: sev });
      }
    }

    var semByLine = SC_CODE.decodeSemTokens(currentSemTokens);
    var hintsByLine = {};
    if (showHints && currentHints && currentHints.length) {
      for (var hi = 0; hi < currentHints.length; hi++) {
        var h = currentHints[hi];
        if (!h || !h.position) continue;
        var hl = h.position.line;
        var hc = typeof h.position.character === 'number' ? h.position.character : 0;
        var lbl = hintLabelText(h);
        if (!lbl) continue;
        if (!hintsByLine[hl]) hintsByLine[hl] = [];
        hintsByLine[hl].push({ col: hc, label: lbl });
      }
    }

    var rendered = SC_CODE.renderCodeLines(text, {
      semByLine: semByLine,
      diagByLine: diagByLine,
      lineSev: lineSev,
      hintsByLine: hintsByLine
    });
    if (gutterEl) {
      gutterEl.innerHTML = rendered.gutterHtml;
      activeGutterLine = -1;
    }
    if (!highlightEl) return;
    highlightEl.innerHTML = rendered.highlightHtml;
    measureInlayHints();
    renderCaretAndSelection(false);
  }

  function renderProblems() {
    var errs = 0;
    var warns = 0;
    for (var i = 0; i < currentDiags.length; i++) {
      var sev = currentDiags[i].severity || 1;
      if (sev === 1) errs += 1;
      else if (sev === 2) warns += 1;
    }
    if (probCountEl) {
      probCountEl.textContent = String(currentDiags.length);
      probCountEl.className = 'play-prob-count' + (errs > 0 ? ' has-err' : warns > 0 ? ' has-warn' : '');
    }
    if (lspReady) {
      if (errs > 0) {
        setLspBadge('LSP · ' + errs + (errs === 1 ? ' error' : ' errors'), 'lsp-err');
      } else if (warns > 0) {
        setLspBadge('LSP · ' + warns + (warns === 1 ? ' warning' : ' warnings'), 'lsp-warn');
      } else {
        setLspBadge('LSP · ok', 'lsp-ok');
      }
    }
    if (!problemsEl) return;
    problemsEl.textContent = '';
    if (currentDiags.length === 0) {
      var emp = document.createElement('div');
      emp.className = 'play-prob-empty';
      emp.textContent = lspReady ? 'No problems have been detected in the workspace.' : 'No diagnostics.';
      problemsEl.appendChild(emp);
      return;
    }
    var hdr = document.createElement('div');
    hdr.className = 'play-prob-file';
    hdr.innerHTML = '<span>main.spc</span><span class="play-prob-file-badge">' + currentDiags.length + '</span>';
    problemsEl.appendChild(hdr);
    for (var j = 0; j < currentDiags.length; j++) {
      (function (diag) {
        var row = document.createElement('button');
        row.type = 'button';
        row.className = 'play-prob-row';
        var sev = diag.severity || 1;
        var iconTxt = sev === 1 ? '&times;' : sev === 2 ? '&#9650;' : 'i';
        var iconCls = sev === 1 ? 'prob-icon-err' : sev === 2 ? 'prob-icon-warn' : 'prob-icon-info';
        var sl = diag.range && diag.range.start ? diag.range.start.line + 1 : 1;
        var sc = diag.range && diag.range.start ? diag.range.start.character + 1 : 1;
        var srcTag = 'super-c' + (diag.code ? '\x28' + diag.code + '\x29' : '');
        row.innerHTML = '<span class="prob-icon ' + iconCls + '" aria-hidden="true">' + iconTxt + '</span>' +
          '<span class="prob-msg">' + escHtml(diag.message || '') + '</span>' +
          '<span class="prob-src">' + escHtml(srcTag) + '</span>' +
          '<span class="prob-loc">[Ln ' + sl + ', Col ' + sc + ']</span>';
        row.addEventListener('click', function () {
          jumpToRange(diag.range);
        });
        problemsEl.appendChild(row);
        if (diag.relatedInformation && diag.relatedInformation.length) {
          for (var ri = 0; ri < diag.relatedInformation.length; ri++) {
            (function (info) {
              if (!info || !info.location || !info.location.range || !info.location.range.start) return;
              var rrow = document.createElement('button');
              rrow.type = 'button';
              rrow.className = 'play-prob-row';
              rrow.style.paddingLeft = '26px';
              var rl = info.location.range.start.line + 1;
              var rc = info.location.range.start.character + 1;
              rrow.innerHTML = '<span class="prob-icon prob-icon-info" aria-hidden="true">i</span>' +
                '<span class="prob-msg">' + escHtml(info.message || '') + '</span>' +
                '<span class="prob-loc">[Ln ' + rl + ', Col ' + rc + ']</span>';
              rrow.addEventListener('click', function () {
                jumpToRange(info.location.range);
              });
              problemsEl.appendChild(rrow);
            })(diag.relatedInformation[ri]);
          }
        }
      })(currentDiags[j]);
    }
  }

  function jumpToRange(range) {
    if (!range || !range.start) return;
    var text = codeEl.value;
    var s = posToOffset(text, range.start.line, range.start.character);
    var e = range.end ? posToOffset(text, range.end.line, range.end.character) : s;
    codeEl.focus({ preventScroll: true });
    codeEl.setSelectionRange(s, Math.max(s, e));
    renderCaretAndSelection(true);
    if (editorStage) {
      var m = getCharMetrics();
      var targetY = Math.max(0, range.start.line * m.lh - editorStage.clientHeight / 3);
      editorStage.scrollTop = targetY;
      syncScroll();
    }
  }

  function syncScroll() {
    if (gutterEl && editorStage) gutterEl.scrollTop = editorStage.scrollTop;
  }

  function hideHover() {
    if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
    if (hoverEl) hoverEl.hidden = true;
    lastHoverCoord = null;
  }

  function scheduleHideHover() {
    if (hoverHideTimer) clearTimeout(hoverHideTimer);
    hoverHideTimer = setTimeout(function () {
      hoverHideTimer = null;
      if (!hoverPointerInside) hideHover();
    }, 220);
  }

  function hideSig() {
    if (sigEl) sigEl.hidden = true;
  }

  function hideComplete() {
    if (compTimer) { clearTimeout(compTimer); compTimer = null; }
    if (compEl) compEl.hidden = true;
    compRawItems = [];
    compItems = [];
    compRowEls = [];
    compListEl = null;
    compDocEl = null;
    compSel = 0;
    compLine = -1;
    compTriggerCtx = '';
  }

  function resetHistory() {
    undoStack = [{
      value: codeEl.value,
      start: codeEl.selectionStart || 0,
      end: codeEl.selectionEnd || 0
    }];
    redoStack = [];
    lastUndoTs = Date.now();
  }

  function recordHistory(forceNew) {
    if (undoApplying) return;
    var snap = {
      value: codeEl.value,
      start: codeEl.selectionStart || 0,
      end: codeEl.selectionEnd || 0
    };
    var now = Date.now();
    if (undoStack.length === 0) {
      undoStack.push(snap);
      redoStack = [];
      lastUndoTs = now;
      return;
    }
    var top = undoStack[undoStack.length - 1];
    if (top.value === snap.value) {
      top.start = snap.start;
      top.end = snap.end;
      return;
    }
    var delta = Math.abs(snap.value.length - top.value.length);
    var coalescable = !forceNew && delta === 1 && (now - lastUndoTs) < 450 && undoStack.length > 1;
    if (coalescable) {
      undoStack[undoStack.length - 1] = snap;
    } else {
      undoStack.push(snap);
      if (undoStack.length > 200) undoStack.shift();
    }
    redoStack = [];
    lastUndoTs = now;
  }

  function applyHistorySnap(snap) {
    if (!snap) return;
    undoApplying = true;
    codeEl.value = snap.value;
    codeEl.selectionStart = snap.start;
    codeEl.selectionEnd = snap.end;
    undoApplying = false;
    hideHover();
    hideComplete();
    hideSig();
    onEditorChanged(false);
    codeEl.focus({ preventScroll: true });
    renderCaretAndSelection(true);
    ensureCaretVisible();
  }

  function performUndo() {
    if (undoStack.length <= 1) return;
    var cur = undoStack.pop();
    redoStack.push(cur);
    if (redoStack.length > 200) redoStack.shift();
    applyHistorySnap(undoStack[undoStack.length - 1]);
  }

  function performRedo() {
    if (redoStack.length === 0) return;
    var next = redoStack.pop();
    undoStack.push(next);
    if (undoStack.length > 200) undoStack.shift();
    applyHistorySnap(next);
  }

  function positionPopover(el, x, y, lh, preferAbove) {
    if (!el) return;
    var vw = window.innerWidth || 900;
    var vh = window.innerHeight || 600;
    el.style.left = '0px';
    el.style.top = '0px';
    el.hidden = false;
    var popW = el.offsetWidth || 280;
    var popH = el.offsetHeight || 80;
    var left = Math.max(8, Math.min(x, vw - popW - 10));
    var top;
    if (preferAbove) {
      top = y - popH - 6;
      if (top < 8) top = y + lh + 6;
      if (top + popH > vh - 8) top = Math.max(8, vh - popH - 8);
    } else {
      top = y + lh + 4;
      if (top + popH > vh - 8 && y - popH - 6 >= 8) top = y - popH - 6;
      if (top + popH > vh - 8) top = Math.max(8, vh - popH - 8);
    }
    el.style.left = Math.round(left) + 'px';
    el.style.top = Math.round(top) + 'px';
  }

  function highlightSuperC(code) {
    return SC_CODE.highlightSuperC(code);
  }

  function renderInlineMd(text) {
    var s = escHtml(text);
    // Intra-doc links like [`String::cstr`] -> clean accented code ref without raw brackets.
    s = s.replace(/\x5b`([^`]+)`\x5d/g, '<code class="hover-ref">$1</code>');
    // Standard markdown links [label](url).
    s = s.replace(/\x5b([^\x5d]+)\x5d\x28(https?:\/\/[^\x29]+)\x29/g, '<a href="$2" target="_blank" rel="noopener">$1</a>');
    // Inline code spans.
    s = s.replace(/`([^`]+)`/g, '<code>$1</code>');
    // Bold and italic.
    s = s.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
    s = s.replace(/(^|[^*])\*([^*\n]+)\*/g, '$1<em>$2</em>');
    return s;
  }

  function renderMdProse(text) {
    var lines = String(text || '').split('\n');
    var html = [];
    var para = [];
    var inList = false;
    function flushPara() {
      if (para.length) {
        html.push('<p>' + renderInlineMd(para.join(' ')) + '</p>');
        para = [];
      }
    }
    function closeList() {
      if (inList) {
        html.push('</ul>');
        inList = false;
      }
    }
    for (var i = 0; i < lines.length; i++) {
      var ln = lines[i].trim();
      if (!ln) {
        flushPara();
        closeList();
        continue;
      }
      var hm = /^(#{1,3})\s+(.+)$/.exec(ln);
      if (hm) {
        flushPara();
        closeList();
        var tag = 'h' + hm[1].length;
        html.push('<' + tag + '>' + renderInlineMd(hm[2]) + '</' + tag + '>');
        continue;
      }
      var lm = /^(?:[-*]|\d+\.)\s+(.+)$/.exec(ln);
      if (lm) {
        flushPara();
        if (!inList) { html.push('<ul>'); inList = true; }
        html.push('<li>' + renderInlineMd(lm[1]) + '</li>');
        continue;
      }
      closeList();
      para.push(ln);
    }
    flushPara();
    closeList();
    return html.join('');
  }

  function isLayoutFence(code) {
    var trimmed = code.trim();
    return /^(?:size|alignment|align|offset):\s*[^\n]+(?:\n(?:size|alignment|align|offset):\s*[^\n]+)*$/i.test(trimmed);
  }

  function renderHoverMarkdown(md) {
    var sections = String(md || '').split(/\n\s*---\s*\n/);
    var rows = [];
    for (var s = 0; s < sections.length; s++) {
      var part = sections[s].trim();
      if (!part) continue;
      // Split section into alternating prose and fenced code tokens.
      var tokens = [];
      var re = /```([A-Za-z0-9_-]*)[ \t]*\n([\s\S]*?)```/g;
      var last = 0;
      var m;
      while ((m = re.exec(part)) !== null) {
        var before = part.slice(last, m.index).trim();
        if (before) tokens.push({ kind: 'md', text: before });
        tokens.push({ kind: 'code', lang: (m[1] || '').toLowerCase(), code: m[2].replace(/\n$/, '') });
        last = re.lastIndex;
      }
      var rest = part.slice(last).trim();
      if (rest) tokens.push({ kind: 'md', text: rest });

      // Leading code/layout fences act as crisp full-bleed VS Code signature/layout rows;
      // prose and example fences live together in a documentation row.
      var idx = 0;
      while (idx < tokens.length && tokens[idx].kind === 'code') {
        var tk = tokens[idx];
        if (isLayoutFence(tk.code)) {
          var lparts = tk.code.trim().split('\n').map(function (l) {
            return '<span>' + escHtml(l.trim()) + '</span>';
          });
          rows.push('<div class="hover-row hover-layout">' + lparts.join('') + '</div>');
        } else {
          var highlighted = (!tk.lang || tk.lang === 'super-c' || tk.lang === 'superc' || tk.lang === 'spc')
            ? highlightSuperC(tk.code)
            : escHtml(tk.code);
          rows.push('<div class="hover-row hover-row-code"><pre><code>' + highlighted + '</code></pre></div>');
        }
        idx += 1;
      }
      if (idx < tokens.length) {
        var docBuf = [];
        for (; idx < tokens.length; idx++) {
          var t = tokens[idx];
          if (t.kind === 'md') {
            docBuf.push(renderMdProse(t.text));
          } else {
            var exCode = (!t.lang || t.lang === 'super-c' || t.lang === 'superc' || t.lang === 'spc')
              ? highlightSuperC(t.code)
              : escHtml(t.code);
            docBuf.push('<pre class="hover-example"><code>' + exCode + '</code></pre>');
          }
        }
        rows.push('<div class="hover-row hover-md">' + docBuf.join('') + '</div>');
      }
    }
    return rows.join('');
  }

  function showHover(hover, pos) {
    if (!hoverEl || !pos) return;
    var rows = [];
    for (var i = 0; i < currentDiags.length; i++) {
      var d = currentDiags[i];
      if (!d || !d.range || !d.range.start || !d.range.end) continue;
      if (pos.line >= d.range.start.line && pos.line <= d.range.end.line) {
        var inCol = (pos.line > d.range.start.line || pos.character >= d.range.start.character) &&
          (pos.line < d.range.end.line || pos.character <= Math.max(d.range.end.character, d.range.start.character + 1));
        if (inCol) {
          var sev = d.severity || 1;
          var cls = sev === 1 ? 'hover-diag-err' : sev === 2 ? 'hover-diag-warn' : 'hover-diag-info';
          var ic = sev === 1 ? '<span class="prob-icon prob-icon-err" aria-hidden="true">&times;</span>' : sev === 2 ? '<span class="prob-icon prob-icon-warn" aria-hidden="true">&#9650;</span>' : '<span class="prob-icon prob-icon-info" aria-hidden="true">i</span>';
          var codeTag = d.code ? ' [' + d.code + ']' : '';
          var relHtml = '';
          if (d.relatedInformation && d.relatedInformation.length) {
            for (var ri = 0; ri < d.relatedInformation.length; ri++) {
              var info = d.relatedInformation[ri];
              if (!info || !info.location || !info.location.range || !info.location.range.start) continue;
              var rl = info.location.range.start.line + 1;
              var rc = info.location.range.start.character + 1;
              relHtml += '<div style="margin-top:4px;opacity:0.85;font-size:12px">main.spc(' + rl + ', ' + rc + '): ' + escHtml(info.message || '') + '</div>';
            }
          }
          rows.push('<div class="hover-row hover-diag ' + cls + '">' + ic + '<span class="hover-diag-msg">' + escHtml((d.message || '') + codeTag) + relHtml + '</span><span class="hover-diag-src">super-c</span></div>');
        }
      }
    }
    var bodyHtml = '';
    if (hover && hover.contents) {
      var val = typeof hover.contents === 'string' ? hover.contents : (hover.contents.value || '');
      if (val) bodyHtml = renderHoverMarkdown(val);
    }
    if (!rows.length && !bodyHtml) {
      hideHover();
      return;
    }
    hoverEl.innerHTML = rows.join('') + bodyHtml;
    var pt = posToClientCoords(pos.line, pos.character);
    positionPopover(hoverEl, pt.x, pt.y, pt.lh, true);
  }

  function firstLineDetail(detail) {
    if (!detail) return '';
    var s = String(detail).split('\n')[0].trim();
    if (s.length > 56) s = s.slice(0, 55) + '…';
    return s;
  }

  function scoreCompletion(item, prefixLower, prefixRaw) {
    var label = String(item.filterText || item.label || '');
    var lower = label.toLowerCase();
    if (!prefixLower) {
      return { ok: true, score: 0, ranges: [] };
    }
    if (label.indexOf(prefixRaw) === 0) {
      return { ok: true, score: label === prefixRaw ? 0 : 1, ranges: [[0, prefixRaw.length]] };
    }
    if (lower.indexOf(prefixLower) === 0) {
      return { ok: true, score: 5, ranges: [[0, prefixLower.length]] };
    }
    var subIdx = lower.indexOf(prefixLower);
    if (subIdx >= 0) {
      var wordBoundary = subIdx === 0 || label.charAt(subIdx - 1) === '_' || (label.charAt(subIdx) >= 'A' && label.charAt(subIdx) <= 'Z');
      return { ok: true, score: (wordBoundary ? 15 : 25) + subIdx, ranges: [[subIdx, subIdx + prefixLower.length]] };
    }
    var pi = 0;
    var ranges = [];
    for (var li = 0; li < lower.length && pi < prefixLower.length; li++) {
      if (lower.charAt(li) === prefixLower.charAt(pi)) {
        if (ranges.length && ranges[ranges.length - 1][1] === li) ranges[ranges.length - 1][1] = li + 1;
        else ranges.push([li, li + 1]);
        pi += 1;
      }
    }
    if (pi === prefixLower.length) {
      return { ok: true, score: 45 + lower.length, ranges: ranges };
    }
    return { ok: false, score: 9999, ranges: [] };
  }

  function highlightLabelMatches(label, ranges) {
    if (!ranges || !ranges.length) return escHtml(label);
    var out = [];
    var cur = 0;
    for (var i = 0; i < ranges.length; i++) {
      var s = ranges[i][0];
      var e = ranges[i][1];
      if (s > cur) out.push(escHtml(label.slice(cur, s)));
      out.push('<mark class="comp-match">' + escHtml(label.slice(s, e)) + '</mark>');
      cur = e;
    }
    if (cur < label.length) out.push(escHtml(label.slice(cur)));
    return out.join('');
  }

  function filterAndRenderCompletions() {
    if (!compEl || !compRawItems.length) {
      hideComplete();
      return;
    }
    var cur = codeEl.selectionStart;
    if (cur < compStartOff) {
      hideComplete();
      return;
    }
    var prefixRaw = codeEl.value.slice(compStartOff, cur);
    if (/[^A-Za-z0-9_]/.test(prefixRaw)) {
      hideComplete();
      return;
    }
    var prefixLower = prefixRaw.toLowerCase();
    var scored = [];
    for (var i = 0; i < compRawItems.length; i++) {
      var it = compRawItems[i];
      var sc = scoreCompletion(it, prefixLower, prefixRaw);
      if (sc.ok) scored.push({ item: it, score: sc.score, ranges: sc.ranges });
    }
    scored.sort(function (a, b) {
      if (a.score !== b.score) return a.score - b.score;
      var sa = String(a.item.sortText || a.item.label || '');
      var sb = String(b.item.sortText || b.item.label || '');
      return sa < sb ? -1 : sa > sb ? 1 : 0;
    });
    compItems = scored.slice(0, 60);
    if (compItems.length === 0) {
      hideComplete();
      return;
    }
    if (compSel >= compItems.length) compSel = 0;
    renderCompleteMenu();
  }

  function renderCompleteDoc(docEl, entry) {
    if (!docEl) return;
    if (!entry || !entry.item) {
      docEl.hidden = true;
      return;
    }
    var item = entry.item;
    var rows = [];
    if (item.detail) {
      rows.push('<div class="hover-row hover-row-code"><pre><code>' + highlightSuperC(item.detail) + '</code></pre></div>');
    }
    var docVal = '';
    if (item.documentation) {
      docVal = typeof item.documentation === 'string' ? item.documentation : (item.documentation.value || '');
    }
    if (docVal) {
      rows.push(renderHoverMarkdown(docVal));
    }
    if (!rows.length) {
      docEl.hidden = true;
      return;
    }
    docEl.innerHTML = rows.join('');
    docEl.hidden = false;
  }

  function scrollSelectedCompletionIntoView() {
    if (!compListEl || !compRowEls.length) return;
    var row = compRowEls[compSel];
    if (!row) return;
    var top = row.offsetTop;
    var bot = top + row.offsetHeight;
    if (top < compListEl.scrollTop) {
      compListEl.scrollTop = top;
    } else if (bot > compListEl.scrollTop + compListEl.clientHeight) {
      compListEl.scrollTop = bot - compListEl.clientHeight;
    }
  }

  function updateCompleteSelection(nextIdx) {
    if (!compItems.length || !compRowEls.length) return;
    var lim = compItems.length;
    var clamped = ((nextIdx % lim) + lim) % lim;
    if (compRowEls[compSel]) {
      compRowEls[compSel].classList.remove('selected');
      compRowEls[compSel].setAttribute('aria-selected', 'false');
    }
    compSel = clamped;
    if (compRowEls[compSel]) {
      compRowEls[compSel].classList.add('selected');
      compRowEls[compSel].setAttribute('aria-selected', 'true');
    }
    renderCompleteDoc(compDocEl, compItems[compSel]);
    scrollSelectedCompletionIntoView();
  }

  function renderCompleteMenu() {
    if (!compEl || compItems.length === 0) {
      hideComplete();
      return;
    }
    compEl.textContent = '';
    compListEl = document.createElement('div');
    compListEl.className = 'comp-list';
    compDocEl = document.createElement('div');
    compDocEl.className = 'comp-doc';
    compDocEl.hidden = true;
    compRowEls = [];
    for (var i = 0; i < compItems.length; i++) {
      (function (idx, entry) {
        var item = entry.item;
        var row = document.createElement('button');
        row.type = 'button';
        row.tabIndex = -1;
        row.className = 'comp-item' + (idx === compSel ? ' selected' : '');
        row.setAttribute('role', 'option');
        row.setAttribute('aria-selected', idx === compSel ? 'true' : 'false');
        var kinfo = COMP_KINDS[item.kind] || { tag: 's', cls: '' };
        var detStr = firstLineDetail(item.detail);
        var det = detStr ? '<span class="comp-detail">' + escHtml(detStr) + '</span>' : '';
        row.innerHTML = '<span class="comp-kind ' + kinfo.cls + '">' + kinfo.tag + '</span>' +
          '<span class="comp-label">' + highlightLabelMatches(String(item.label || ''), entry.ranges) + '</span>' + det;
        row.addEventListener('mousedown', function (ev) {
          ev.preventDefault();
          applyCompletion(idx);
        });
        row.addEventListener('mousemove', function (ev) {
          if (ev.clientX === lastCompMouseX && ev.clientY === lastCompMouseY) return;
          lastCompMouseX = ev.clientX;
          lastCompMouseY = ev.clientY;
          if (compSel !== idx) updateCompleteSelection(idx);
        });
        compRowEls.push(row);
        compListEl.appendChild(row);
      })(i, compItems[i]);
    }
    compEl.appendChild(compListEl);
    compEl.appendChild(compDocEl);
    renderCompleteDoc(compDocEl, compItems[compSel]);
    var pos = offsetToPos(codeEl.value, compStartOff);
    var pt = posToClientCoords(pos.line, pos.character);
    positionPopover(compEl, pt.x, pt.y, pt.lh, false);
    scrollSelectedCompletionIntoView();
  }

  function applyCompletion(idx) {
    var entry = compItems[idx];
    if (!entry || !entry.item) return;
    recordHistory(true);
    var item = entry.item;
    var rawText = (item.textEdit && typeof item.textEdit.newText === 'string')
      ? item.textEdit.newText
      : (item.insertText || item.label || '');
    var ins = rawText.replace(new RegExp('\\$\\x7b\\d+:([^\\x7d]*)\\x7d', 'g'), '$1').replace(/\$\d+/g, '');
    var cur = codeEl.selectionStart;
    var start = compStartOff;
    var end = cur;
    if (item.textEdit && item.textEdit.range && item.textEdit.range.start && item.textEdit.range.end) {
      start = posToOffset(codeEl.value, item.textEdit.range.start.line, item.textEdit.range.start.character);
      end = posToOffset(codeEl.value, item.textEdit.range.end.line, item.textEdit.range.end.character);
    } else if (start > cur) {
      start = cur;
    }
    codeEl.value = codeEl.value.slice(0, start) + ins + codeEl.value.slice(end);
    var nextPos = start + ins.length;
    codeEl.selectionStart = codeEl.selectionEnd = nextPos;
    recordHistory(true);
    hideComplete();
    onEditorChanged(false);
    codeEl.focus({ preventScroll: true });
    renderCaretAndSelection(true);
    ensureCaretVisible();
  }

  function showSignature(sig) {
    if (!sigEl || !sig || !sig.signatures || sig.signatures.length === 0) {
      hideSig();
      return;
    }
    var sigIdx = sig.activeSignature || 0;
    var activeSig = sig.signatures[sigIdx] || sig.signatures[0];
    var label = activeSig.label || '';
    var activeParam = typeof sig.activeParameter === 'number' ? sig.activeParameter : (activeSig.activeParameter || 0);
    var html = highlightSuperCLine(label);
    var paramDoc = '';
    if (activeSig.parameters && activeSig.parameters[activeParam]) {
      var param = activeSig.parameters[activeParam];
      var pLbl = param.label;
      if (typeof pLbl === 'string' && pLbl) {
        var idx = label.indexOf(pLbl);
        if (idx >= 0) {
          html = highlightSuperCLine(label.slice(0, idx)) +
            '<span class="sig-active">' + escHtml(pLbl) + '</span>' +
            highlightSuperCLine(label.slice(idx + pLbl.length));
        }
      } else if (Array.isArray(pLbl) && pLbl.length === 2) {
        var ps = Math.max(0, Math.min(pLbl[0], label.length));
        var pe = Math.max(ps, Math.min(pLbl[1], label.length));
        html = highlightSuperCLine(label.slice(0, ps)) +
          '<span class="sig-active">' + escHtml(label.slice(ps, pe)) + '</span>' +
          highlightSuperCLine(label.slice(pe));
      }
      if (param.documentation) {
        paramDoc = typeof param.documentation === 'string' ? param.documentation : (param.documentation.value || '');
      }
    }
    var sigDoc = '';
    if (activeSig.documentation) {
      sigDoc = typeof activeSig.documentation === 'string' ? activeSig.documentation : (activeSig.documentation.value || '');
    }
    var idxBadge = sig.signatures.length > 1 ? '<span class="sig-index">' + (sigIdx + 1) + '/' + sig.signatures.length + '</span>' : '';
    var rows = ['<div class="hover-row hover-row-code sig-head">' + idxBadge + '<pre><code>' + html + '</code></pre></div>'];
    if (paramDoc || sigDoc) {
      var docText = paramDoc && sigDoc ? (paramDoc + '\n\n' + sigDoc) : (paramDoc || sigDoc);
      rows.push(renderHoverMarkdown(docText));
    }
    sigEl.innerHTML = rows.join('');
    var pos = offsetToPos(codeEl.value, codeEl.selectionStart);
    var pt = posToClientCoords(pos.line, pos.character);
    positionPopover(sigEl, pt.x, pt.y, pt.lh, true);
  }

  function applyTextEdits(edits) {
    if (!edits || edits.length === 0) return;
    recordHistory(true);
    var text = codeEl.value;
    var sorted = edits.slice().sort(function (a, b) {
      if (a.range.start.line !== b.range.start.line) return b.range.start.line - a.range.start.line;
      return b.range.start.character - a.range.start.character;
    });
    for (var i = 0; i < sorted.length; i++) {
      var ed = sorted[i];
      var s = posToOffset(text, ed.range.start.line, ed.range.start.character);
      var e = posToOffset(text, ed.range.end.line, ed.range.end.character);
      text = text.slice(0, s) + (ed.newText || '') + text.slice(e);
    }
    codeEl.value = text;
    recordHistory(true);
    onEditorChanged(true);
  }

  function scheduleLspSync(immediate) {
    if (!ready || !worker) return;
    if (lspSyncTimer) {
      clearTimeout(lspSyncTimer);
      lspSyncTimer = null;
    }
    var run = function () {
      lspSyncTimer = null;
      lspVersion += 1;
      reqId += 1;
      setLspBadge('LSP · analyzing...', 'lsp-busy');
      postWorker({
        type: 'lsp-sync',
        id: reqId,
        version: lspVersion,
        code: codeEl.value,
        wantTokens: true,
        wantHints: showHints
      });
    };
    if (immediate) run();
    else lspSyncTimer = setTimeout(run, 180);
  }

  function isInsideCommentOrString(text, off) {
    var lineStart = text.lastIndexOf('\n', off - 1) + 1;
    var inStr = 0;
    for (var i = lineStart; i < off; i++) {
      var c = text.charCodeAt(i);
      if (inStr) {
        if (c === 92 && i + 1 < off) { i += 1; continue; }
        if (c === inStr) inStr = 0;
        continue;
      }
      if (c === 47 && i + 1 < off && text.charCodeAt(i + 1) === 47) return true;
      if (c === 34 || c === 39) inStr = c;
    }
    return inStr !== 0;
  }

  function requestCompletion(triggerCtx) {
    if (!ready || !worker) return;
    if (compTimer) { clearTimeout(compTimer); compTimer = null; }
    var cur = codeEl.selectionStart;
    var txt = codeEl.value;
    var start = cur;
    while (start > 0 && /[A-Za-z0-9_]/.test(txt.charAt(start - 1))) start -= 1;
    compStartOff = start;
    var pos = offsetToPos(txt, cur);
    compLine = pos.line;
    compTriggerCtx = triggerCtx || '';
    reqId += 1;
    lastCompReqId = reqId;
    postWorker({ type: 'lsp-complete', id: reqId, code: txt, version: lspVersion, line: pos.line, character: pos.character });
  }

  function scheduleCompletion(delayMs, triggerCtx) {
    if (!ready || !worker) return;
    if (compTimer) clearTimeout(compTimer);
    if (!delayMs) {
      requestCompletion(triggerCtx);
      return;
    }
    compTimer = setTimeout(function () {
      compTimer = null;
      requestCompletion(triggerCtx);
    }, delayMs);
  }

  function requestSignature() {
    if (!ready || !worker) return;
    var pos = offsetToPos(codeEl.value, codeEl.selectionStart);
    reqId += 1;
    lastSigReqId = reqId;
    postWorker({ type: 'lsp-sig', id: reqId, code: codeEl.value, version: lspVersion, line: pos.line, character: pos.character });
  }

  function requestDefinition(pos) {
    if (!ready || !worker) return;
    reqId += 1;
    lastDefReqId = reqId;
    postWorker({ type: 'lsp-def', id: reqId, code: codeEl.value, version: lspVersion, line: pos.line, character: pos.character });
  }

  function shiftCachedLspOverlays(oldText, newText) {
    if (oldText === newText) return;
    if ((!currentSemTokens || currentSemTokens.length < 5) && (!currentHints || !currentHints.length)) return;
    var oldLen = oldText.length;
    var newLen = newText.length;
    var minLen = Math.min(oldLen, newLen);
    var prefix = 0;
    while (prefix < minLen && oldText.charCodeAt(prefix) === newText.charCodeAt(prefix)) prefix += 1;
    var suffix = 0;
    while (suffix < minLen - prefix && oldText.charCodeAt(oldLen - 1 - suffix) === newText.charCodeAt(newLen - 1 - suffix)) suffix += 1;
    var oldEndOff = oldLen - suffix;
    var newEndOff = newLen - suffix;
    var oldStart = offsetToPos(oldText, prefix);
    var oldEnd = offsetToPos(oldText, oldEndOff);
    var newEnd = offsetToPos(newText, newEndOff);
    var dLine = newEnd.line - oldEnd.line;

    if (currentSemTokens && currentSemTokens.length >= 5) {
      var shifted = [];
      var tl = 0;
      var tc = 0;
      var prevL = 0;
      var prevC = 0;
      for (var i = 0; i + 4 < currentSemTokens.length; i += 5) {
        var dl = currentSemTokens[i];
        var dc = currentSemTokens[i + 1];
        var len = currentSemTokens[i + 2];
        var ttype = currentSemTokens[i + 3];
        var tmod = currentSemTokens[i + 4];
        tl += dl;
        tc = dl === 0 ? tc + dc : dc;
        var nl = tl;
        var nc = tc;
        var before = tl < oldStart.line || (tl === oldStart.line && tc + len <= oldStart.character);
        var after = tl > oldEnd.line || (tl === oldEnd.line && tc >= oldEnd.character);
        if (!before && !after) continue;
        if (after) {
          if (tl === oldEnd.line) {
            nl = newEnd.line;
            nc = newEnd.character + (tc - oldEnd.character);
          } else {
            nl = tl + dLine;
          }
        }
        if (nl < 0 || nc < 0) continue;
        var outDl = nl - prevL;
        var outDc = outDl === 0 ? nc - prevC : nc;
        shifted.push(outDl, outDc, len, ttype, tmod);
        prevL = nl;
        prevC = nc;
      }
      currentSemTokens = shifted;
    }

    if (currentHints && currentHints.length) {
      var nextHints = [];
      for (var hi = 0; hi < currentHints.length; hi++) {
        var h = currentHints[hi];
        if (!h || !h.position) continue;
        var hl = h.position.line;
        var hc = typeof h.position.character === 'number' ? h.position.character : 0;
        var hBefore = hl < oldStart.line || (hl === oldStart.line && hc <= oldStart.character);
        var hAfter = hl > oldEnd.line || (hl === oldEnd.line && hc >= oldEnd.character);
        if (!hBefore && !hAfter) continue;
        var nhl = hl;
        var nhc = hc;
        if (hAfter && !hBefore) {
          if (hl === oldEnd.line) {
            nhl = newEnd.line;
            nhc = newEnd.character + (hc - oldEnd.character);
          } else {
            nhl = hl + dLine;
          }
        }
        nextHints.push({ position: { line: nhl, character: nhc }, label: h.label, kind: h.kind });
      }
      currentHints = nextHints;
    }
  }

  function primaryExecMode() {
    var txt = codeEl ? codeEl.value : '';
    var hasMain = /(?:^|\n)\s*(?:pub\s+)?fn\s+main\s*\x28/.test(txt);
    if (!hasMain && /(?:^|\n)\s*@test\b/.test(txt)) return 'test';
    if (!hasMain && /(?:^|\n)\s*@bench\b/.test(txt)) return 'bench';
    return 'run';
  }

  function syncTestBenchButtons() {
    var txt = codeEl ? codeEl.value : '';
    var hasTest = /(?:^|\n)\s*@test\b/.test(txt);
    var hasBench = /(?:^|\n)\s*@bench\b/.test(txt);
    var prim = primaryExecMode();
    if (btnTest) {
      btnTest.hidden = !hasTest;
      btnTest.classList.toggle('btn-primary', prim === 'test');
    }
    if (btnBench) {
      btnBench.hidden = !hasBench;
      btnBench.classList.toggle('btn-primary', prim === 'bench');
    }
    if (btnRun) {
      btnRun.classList.toggle('btn-primary', prim === 'run');
    }
  }

  function onEditorChanged(immediateSync) {
    syncTestBenchButtons();
    shiftCachedLspOverlays(lastSyncedCode, codeEl.value);
    lastSyncedCode = codeEl.value;
    if (!ready && (!currentHints || !currentHints.length)) currentHints = [];
    renderEditorOverlay();
    scheduleLspSync(immediateSync);
  }

  function switchTab(name, skipAutoRun) {
    activeTab = name;
    for (var i = 0; i < tabs.length; i++) {
      var active = tabs[i].getAttribute('data-tab') === name;
      tabs[i].classList.toggle('active', active);
      tabs[i].setAttribute('aria-selected', active ? 'true' : 'false');
    }
    outputEl.hidden = name !== 'output';
    if (problemsEl) problemsEl.hidden = name !== 'problems';
    if (hotspotEl) hotspotEl.hidden = name !== 'hotspot';
    if (inspectPanelEl) inspectPanelEl.hidden = name !== 'inspect';
    gbHoverLine = 0;
    renderCaretAndSelection(false);
    if (skipAutoRun) return;
    if (name === 'inspect') {
      if (!inspectData || inspectKey !== currentInspectKey()) {
        if (ready && !busy) runAction('inspect');
        else pendingTabAction = 'inspect';
      }
    } else if (name === 'hotspot') {
      if (hotspotKey !== codeEl.value) {
        if (ready && !busy) runAction('hotspot');
        else pendingTabAction = 'hotspot';
      }
    } else {
      pendingTabAction = '';
    }
  }

  for (var sb = 0; sb < stageBtns.length; sb++) {
    stageBtns[sb].addEventListener('click', function () {
      setInspectStage(this.getAttribute('data-stage'));
    });
  }

  for (var t = 0; t < tabs.length; t++) {
    tabs[t].addEventListener('click', function () {
      switchTab(this.getAttribute('data-tab'));
    });
  }

  if (lspBadgeEl) {
    lspBadgeEl.addEventListener('click', function () {
      switchTab('problems');
    });
  }

  if (btnHints) {
    btnHints.addEventListener('click', function () {
      showHints = !showHints;
      btnHints.classList.toggle('active', showHints);
      if (showHints && ready) scheduleLspSync(true);
      else renderEditorOverlay();
    });
  }

  function encodeShare(text) {
    var bytes = new TextEncoder().encode(text);
    var bin = '';
    for (var i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  }

  function decodeShare(hash) {
    try {
      var b64 = hash.replace(/-/g, '+').replace(/_/g, '/');
      while (b64.length % 4) b64 += '=';
      var bin = atob(b64);
      var bytes = new Uint8Array(bin.length);
      for (var i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
      return new TextDecoder().decode(bytes);
    } catch (_) {
      return null;
    }
  }

  function postWorker(msg, transfer) {
    if (!workerPort) return;
    if (transfer && transfer.length) workerPort.postMessage(msg, transfer);
    else workerPort.postMessage(msg);
  }

  function applyExampleSnapshot(name, force) {
    if ((!force && lspReady) || !exampleSnapshots || !name) return;
    var snap = exampleSnapshots[name];
    if (!snap || codeEl.value !== EXAMPLES[name]) return;
    currentDiags = Array.isArray(snap.diagnostics) ? snap.diagnostics : [];
    if (Array.isArray(snap.semanticTokens)) currentSemTokens = snap.semanticTokens;
    if (Array.isArray(snap.inlayHints)) currentHints = snap.inlayHints;
    lastSyncedCode = codeEl.value;
    renderEditorOverlay();
    renderProblems();
  }

  function loadExampleSnapshots() {
    if (window.location.protocol === 'file:' || shell.getAttribute('data-bundled') !== 'true') return;
    if (cachedExampleSnapshots) {
      exampleSnapshots = cachedExampleSnapshots;
      var ck = exampleEl ? exampleEl.value : 'hello';
      if (codeEl.value === EXAMPLES[ck]) applyExampleSnapshot(ck);
      return;
    }
    fetch('play/examples-lsp.json').then(function (r) {
      return r.ok ? r.json() : null;
    }).then(function (data) {
      if (!data) return;
      cachedExampleSnapshots = data;
      if (!mounted) return;
      exampleSnapshots = data;
      var k = exampleEl ? exampleEl.value : 'hello';
      if (codeEl.value === EXAMPLES[k]) applyExampleSnapshot(k);
    }).catch(function () {});
  }

  function loadInitialCode() {
    loadExampleSnapshots();
    var h = window.location.hash || '';
    if (h.indexOf('#code=') === 0) {
      var decoded = decodeShare(h.slice(6));
      if (decoded !== null) {
        codeEl.value = decoded;
        resetHistory();
        renderEditorOverlay();
        return;
      }
    }
    try {
      var saved = sessionStorage.getItem('sc_play_snippet');
      if (saved) {
        sessionStorage.removeItem('sc_play_snippet');
        codeEl.value = saved;
        resetHistory();
        renderEditorOverlay();
        return;
      }
    } catch (_) {}
    codeEl.value = EXAMPLES.hello;
    lastSyncedCode = codeEl.value;
    resetHistory();
    renderEditorOverlay();
  }

  function startWorker() {
    if (window.location.protocol === 'file:') {
      setStatus('HTTP required for WebAssembly Worker', 'status-warn');
      setLspBadge('LSP · offline', 'lsp-warn');
      showBanner('Browsers restrict Web Workers and Wasm fetch on file:// URLs. Serve this folder locally: python3 -m http.server -d . 8000');
      loaderEl.hidden = false;
      setBusy(false);
      return;
    }
    var workerUrl = shell.getAttribute('data-worker') || 'play-worker.js';
    function onWorkerMessage(ev) {
      if (!mounted) return;
      var msg = ev.data || {};
      if (msg.id && String(msg.id).indexOf('s_') === 0) return;
      if (msg.type === 'prewarmed') return;
      if (msg.type === 'ready') {
        ready = true;
        loaderEl.hidden = true;
        showBanner('');
        setStatus('Ready (Wasm, ' + msg.stdFiles + ' std files)', 'status-ok');
        setBusy(false);
        scheduleLspSync(true);
      } else if (msg.type === 'not-bundled') {
        ready = false;
        loaderEl.hidden = false;
        setStatus('Wasm bundle not staged', 'status-warn');
        setLspBadge('LSP · offline', 'lsp-warn');
        setBusy(false);
      } else if (msg.type === 'status') {
        setStatus(msg.text || 'Working...', 'status-busy');
      } else if (msg.type === 'lsp-sync') {
        if (msg.version !== lspVersion) return;
        lspReady = true;
        currentDiags = Array.isArray(msg.diagnostics) ? msg.diagnostics : [];
        if (Array.isArray(msg.semanticTokens)) currentSemTokens = msg.semanticTokens;
        if (Array.isArray(msg.inlayHints)) currentHints = msg.inlayHints;
        lastSyncedCode = codeEl.value;
        renderEditorOverlay();
        renderProblems();
        if (!warmedOnce && ready && workerPort) {
          warmedOnce = true;
          postWorker({ type: 'warmup', code: codeEl.value, opts: getCompilerOpts() });
        }
      } else if (msg.type === 'warmed') {
        if (!busy && msg.ok && metricsEl && !metricsEl.textContent) {
          metricsEl.textContent = 'warmed in ' + msg.compileMs + ' ms';
        }
      } else if (msg.type === 'lsp-hover') {
        if (msg.id !== lastHoverReqId || !lastHoverCoord) return;
        showHover(msg.hover, lastHoverCoord);
      } else if (msg.type === 'lsp-complete') {
        if (msg.id !== lastCompReqId) return;
        compRawItems = Array.isArray(msg.items) ? msg.items : [];
        compSel = 0;
        filterAndRenderCompletions();
      } else if (msg.type === 'lsp-sig') {
        if (msg.id !== lastSigReqId) return;
        showSignature(msg.sig);
      } else if (msg.type === 'lsp-def') {
        if (msg.id !== lastDefReqId) return;
        var loc = msg.location;
        if (!loc) {
          setStatus('No definition found at cursor', 'status-warn');
          return;
        }
        if (Array.isArray(loc)) loc = loc[0];
        if (!loc || !loc.uri) {
          setStatus('No definition found at cursor', 'status-warn');
          return;
        }
        if (loc.uri === 'file:///work/main.spc') {
          jumpToRange(loc.range);
          setStatus('Jumped to line ' + (loc.range.start.line + 1), 'status-ok');
        } else {
          var p = loc.uri.replace(/^file:\/\//, '');
          var lineNo = loc.range && loc.range.start ? (loc.range.start.line + 1) : 1;
          setStatus('Defined in ' + p + ':' + lineNo, 'status-ok');
        }
      } else if (msg.type === 'lsp-fmt') {
        if (msg.id !== lastFmtReqId) return;
        setBusy(false);
        if (Array.isArray(msg.edits) && msg.edits.length > 0) {
          applyTextEdits(msg.edits);
          setStatus('Formatted in ' + msg.ms + ' ms', 'status-ok');
        } else if (Array.isArray(msg.edits)) {
          setStatus('Already formatted (' + msg.ms + ' ms)', 'status-ok');
        } else {
          runAction('fmt-cli');
        }
      } else if (msg.type === 'result') {
        setBusy(false);
        var mode = msg.mode;
        if (mode === 'fmt') {
          if (msg.exitCode === 0 && typeof msg.formatted === 'string') {
            recordHistory(true);
            codeEl.value = msg.formatted;
            recordHistory(true);
            onEditorChanged(true);
            setStatus('Formatted in ' + msg.compileMs + ' ms', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Format failed.').trim();
            setStatus('Format failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'emit-c') {
          var cfiles = Array.isArray(msg.emittedCFiles) ? msg.emittedCFiles : [];
          if (msg.exitCode === 0 && cfiles.length > 0) {
            var tarBytes = buildTarArchive(cfiles, 'super-c-c11');
            var blob = new Blob([tarBytes], { type: 'application/x-tar' });
            var url = URL.createObjectURL(blob);
            var a = document.createElement('a');
            a.href = url;
            a.download = 'super-c-c11.tar';
            document.body.appendChild(a);
            a.click();
            document.body.removeChild(a);
            setTimeout(function () { URL.revokeObjectURL(url); }, 1000);
            metricsEl.textContent = 'C11 archive · ' + cfiles.length + ' files · ' + msg.compileMs + ' ms';
            setStatus('Downloaded super-c-c11.tar (' + cfiles.length + ' files)', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Download C11 failed.').trim();
            setStatus('Download C11 failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'test') {
        var tCachePath = '/tmp/cache/.play_test/' + hashCodeText(code || '') + '.wasm';
        var tBytes = fs.readBytes(tCachePath);
        var tCached = !!(tBytes && tBytes.length > 8);
        var tCompileMs = 0;
        var tCompErr = '';
        if (!tCached) {
          fs.mkdirp('/tmp/cache/.play_build_test');
          fs.nodes.delete('/work/test.wasm');
          var rt = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'test', '--target=wasm', '--no-run', '--jobs=1', '--out-dir=/tmp/cache/.play_build_test', '-O2', '-o', '/work/test.wasm', '/work/main.spc'],
            baseEnv
          );
          tCompileMs = Date.now() - t0;
          if (rt.exitCode !== 0) {
            return {
              mode: 'test',
              exitCode: rt.exitCode,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr),
              compileMs: tCompileMs
            };
          }
          tBytes = fs.readBytes('/work/test.wasm');
          if (!tBytes || tBytes.length <= 8) {
            return {
              mode: 'test',
              exitCode: 1,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr) + '\nplayground: compiler did not emit /work/test.wasm',
              compileMs: tCompileMs
            };
          }
          tCompErr = stripWorkPrefix(rt.stderr);
          fs.mkdirp('/tmp/cache/.play_test');
          fs.writeBytes(tCachePath, new Uint8Array(tBytes));
        }
        var tt1 = Date.now();
        var testMod = new WebAssembly.Module(tBytes);
        var testFs = new MemFS();
        testFs.mkdirp('/work');
        testFs.mkdirp('/tmp');
        var trr = runWasmSync(testMod, testFs, ['__tests'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'test',
          cached: tCached,
          exitCode: trr.exitCode,
          stdout: trr.stdout,
          stderr: (tCompErr ? tCompErr + '\n' : '') + trr.stderr,
          compileMs: tCompileMs,
          runMs: Date.now() - tt1
        };
      }
      if (mode === 'bench') {
        var bCachePath = '/tmp/cache/.play_bench/' + hashCodeText(code || '') + '.wasm';
        var bBytes = fs.readBytes(bCachePath);
        var bCached = !!(bBytes && bBytes.length > 8);
        var bCompileMs = 0;
        var bCompErr = '';
        if (!bCached) {
          fs.mkdirp('/tmp/cache/.play_build_bench');
          fs.nodes.delete('/work/bench.wasm');
          var rbn = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'bench', '--target=wasm', '--no-run', '--profile=release', '--jobs=1', '--out-dir=/tmp/cache/.play_build_bench', '-o', '/work/bench.wasm', '/work/main.spc'],
            baseEnv
          );
          bCompileMs = Date.now() - t0;
          if (rbn.exitCode !== 0) {
            return {
              mode: 'bench',
              exitCode: rbn.exitCode,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr),
              compileMs: bCompileMs
            };
          }
          bBytes = fs.readBytes('/work/bench.wasm');
          if (!bBytes || bBytes.length <= 8) {
            return {
              mode: 'bench',
              exitCode: 1,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr) + '\nplayground: compiler did not emit /work/bench.wasm',
              compileMs: bCompileMs
            };
          }
          bCompErr = stripWorkPrefix(rbn.stderr);
          fs.mkdirp('/tmp/cache/.play_bench');
          fs.writeBytes(bCachePath, new Uint8Array(bBytes));
        }
        var bt1 = Date.now();
        var benchMod = new WebAssembly.Module(bBytes);
        var benchFs = new MemFS();
        benchFs.mkdirp('/work');
        benchFs.mkdirp('/tmp');
        var brr = runWasmSync(benchMod, benchFs, ['bench'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'bench',
          cached: bCached,
          exitCode: brr.exitCode,
          stdout: brr.stdout,
          stderr: (bCompErr ? bCompErr + '\n' : '') + brr.stderr,
          compileMs: bCompileMs,
          runMs: Date.now() - bt1
        };
      }
      if (mode === 'hotspot') {
          var hsText = [msg.stdout, msg.stderr].filter(Boolean).join('\n').trim();
          if (msg.exitCode === 0 && hsText) {
            hotspotKey = msg.hotspotKey || codeEl.value;
            if (hotspotEl) hotspotEl.textContent = hsText;
            switchTab('hotspot', true);
            metricsEl.textContent = 'hotspot ' + msg.compileMs + ' ms';
            setStatus('Hotspot analysis ready', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = hsText || 'Hotspot analysis failed.';
            metricsEl.textContent = 'hotspot ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
            setStatus('Hotspot failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'inspect') {
          if (msg.exitCode === 0 && msg.inspect) {
            inspectKey = msg.inspectKey || currentInspectKey();
            renderInspectResult(msg.inspect);
            switchTab('inspect', true);
            var insTiming = msg.cached ? 'cached (0 ms)' : (msg.compileMs + ' ms');
            metricsEl.textContent = insTiming;
            setStatus('Inspection ready', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Inspection failed.').trim();
            metricsEl.textContent = 'inspect ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
            setStatus('Inspect failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        switchTab('output');
        var parts = [];
        if (msg.stdout) parts.push(msg.stdout);
        if (msg.stderr) parts.push(msg.stderr);
        if (parts.length === 0) {
          if (mode === 'lint' && msg.exitCode === 0) {
            parts.push('No lint warnings.');
          } else {
            parts.push(msg.exitCode === 0 ? '(no output)' : 'Exited with status ' + msg.exitCode);
          }
        }
        outputEl.textContent = parts.join(parts.length > 1 && !parts[0].endsWith('\n') ? '\n' : '');
        if (mode === 'run' || mode === 'test' || mode === 'bench') {
          var timing = msg.cached ? 'cached (0 ms)' : ('compile ' + msg.compileMs + ' ms');
          if (typeof msg.runMs === 'number') timing += ' · run ' + msg.runMs + ' ms';
          metricsEl.textContent = timing + ' · exit ' + msg.exitCode;
        } else if (mode === 'lint') {
          metricsEl.textContent = 'lint ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
        } else {
          metricsEl.textContent = 'check ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
        }
        if (mode === 'lint') {
          setStatus(msg.exitCode === 0 ? 'Lint clean' : 'Lint warnings (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-warn');
        } else if (mode === 'test') {
          setStatus(msg.exitCode === 0 ? 'Tests passed' : 'Tests failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
        } else if (mode === 'bench') {
          setStatus(msg.exitCode === 0 ? 'Bench finished' : 'Bench failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
        } else {
          setStatus(msg.exitCode === 0 ? 'Success' : 'Failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
        }
      } else if (msg.type === 'error') {
        setBusy(false);
        switchTab('output');
        outputEl.textContent = 'Error: ' + (msg.error || 'Unknown error');
        setStatus('Error', 'status-err');
      }
    }
    var preferDedicated = typeof window !== 'undefined' && window.crossOriginIsolated;
    try {
      if (SC_CODE && typeof SC_CODE.acquireWorker === 'function') {
        workerHandle = SC_CODE.acquireWorker(workerUrl, onWorkerMessage);
        workerPort = workerHandle;
      } else if (!preferDedicated && typeof SharedWorker === 'function') {
        worker = new SharedWorker(workerUrl);
        workerPort = worker.port;
        workerPort.onmessage = onWorkerMessage;
        workerPort.start();
      } else {
        worker = new Worker(workerUrl);
        workerPort = worker;
        workerPort.onmessage = onWorkerMessage;
      }
    } catch (err) {
      try {
        worker = new Worker(workerUrl);
        workerPort = worker;
        workerPort.onmessage = onWorkerMessage;
      } catch (err2) {
        setStatus('Worker unavailable', 'status-err');
        showBanner('Could not start playground worker: ' + String(err2 || err));
        loaderEl.hidden = false;
        return;
      }
    }
    postWorker({ type: 'init', bundled: shell.getAttribute('data-bundled') === 'true', baseUrl: '' });
  }

  function runAction(mode) {
    if (!ready || busy || !workerPort) return;
    hideComplete();
    hideHover();
    hideSig();
    if (mode === 'run' || mode === 'test' || mode === 'bench' || mode === 'check' || mode === 'lint' || mode === 'fmt') {
      lastOutputMode = mode;
    }
    if (mode === 'fmt' && lspReady) {
      setBusy(true);
      reqId += 1;
      lastFmtReqId = reqId;
      setStatus('Formatting...', 'status-busy');
      postWorker({ type: 'lsp-fmt', id: reqId, code: codeEl.value, version: lspVersion });
      return;
    }
    var actualMode = mode === 'fmt-cli' ? 'fmt' : mode;
    setBusy(true);
    reqId += 1;
    metricsEl.textContent = '';
    var statusLabel = actualMode === 'run'
      ? 'Compiling & running...'
      : actualMode === 'test'
        ? 'Compiling & running tests...'
        : actualMode === 'bench'
          ? 'Benchmaxxing...'
          : actualMode === 'inspect'
            ? 'Inspecting IR & machine code...'
            : actualMode === 'check'
              ? 'Checking...'
              : actualMode === 'lint'
                ? 'Linting...'
                : actualMode === 'hotspot'
                  ? 'Analyzing hotspots...'
                  : actualMode === 'emit-c'
                    ? 'Building C11 archive...'
                    : 'Formatting...';
    setStatus(statusLabel, 'status-busy');
    postWorker({
      type: 'exec',
      id: reqId,
      mode: actualMode,
      code: codeEl.value,
      opts: actualMode === 'inspect' ? getCompilerOpts() : null,
      inspectKey: actualMode === 'inspect' ? currentInspectKey() : '',
      hotspotKey: actualMode === 'hotspot' ? codeEl.value : ''
    });
  }

  codeEl.addEventListener('input', function () {
    hideHover();
    var cur = codeEl.selectionStart;
    var txt = codeEl.value;
    var ch = cur > 0 ? txt.charAt(cur - 1) : '';
    recordHistory(ch === '\n' || ch === ' ' || ch === ';' || ch === '\x7d');
    onEditorChanged(false);
    renderCaretAndSelection(true);
    ensureCaretVisible();
    var prev2 = cur > 1 ? txt.slice(cur - 2, cur) : '';
    if (isInsideCommentOrString(txt, cur)) {
      hideComplete();
    } else if (ch === '.' || prev2 === '::' || ch === '@' || ch === '\'') {
      scheduleCompletion(0, prev2 === '::' ? '::' : ch);
    } else if (/[A-Za-z0-9_]/.test(ch)) {
      var wordStart = cur;
      while (wordStart > 0 && /[A-Za-z0-9_]/.test(txt.charAt(wordStart - 1))) wordStart -= 1;
      var firstCh = txt.charAt(wordStart);
      if (/[A-Za-z_]/.test(firstCh)) {
        var curPos = offsetToPos(txt, cur);
        if (!compEl.hidden && compRawItems.length > 0 && compStartOff === wordStart && compLine === curPos.line) {
          filterAndRenderCompletions();
        } else {
          scheduleCompletion(50, 'ident');
        }
      } else {
        hideComplete();
      }
    } else {
      hideComplete();
    }
    if (ch === '\x28' || ch === ',' || ch === '<') {
      requestSignature();
    } else if (ch === '\x29' || ch === '>' || ch === '\n' || ch === ';') {
      hideSig();
    }
  });

  function updateCtrlHoverLink(clientX, clientY) {
    if (!ctrlKeyDown) {
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      return;
    }
    var pos = clientToPos(clientX, clientY, false);
    if (!pos) {
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      return;
    }
    var lines = codeEl.value.split('\n');
    var lt = lines[pos.line] || '';
    if (pos.character >= lt.length || !/[A-Za-z0-9_]/.test(lt.charAt(pos.character))) {
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      return;
    }
    var wb = wordBoundsAt(lt, pos.character);
    if (!ctrlHoverLink || ctrlHoverLink.line !== pos.line || ctrlHoverLink.start !== wb.start || ctrlHoverLink.end !== wb.end) {
      ctrlHoverLink = { line: pos.line, start: wb.start, end: wb.end };
      renderCaretAndSelection(false);
    }
  }

  if (editorStage) {
    editorStage.addEventListener('scroll', function () {
      syncScroll();
      hideHover();
      hideComplete();
      hideSig();
    });

    editorStage.addEventListener('mousemove', function (ev) {
      if (dragState) return;
      updateCtrlHoverLink(ev.clientX, ev.clientY);
      if (!ready || !worker || !lspReady) return;
      if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
      if (hoverTimer) clearTimeout(hoverTimer);
      var cx = ev.clientX;
      var cy = ev.clientY;
      hoverTimer = setTimeout(function () {
        hoverTimer = null;
        var pos = clientToPos(cx, cy, false);
        if (!pos) { scheduleHideHover(); return; }
        if (lastHoverCoord && lastHoverCoord.line === pos.line && lastHoverCoord.character === pos.character && hoverEl && !hoverEl.hidden) {
          return;
        }
        lastHoverCoord = pos;
        reqId += 1;
        lastHoverReqId = reqId;
        postWorker({ type: 'lsp-hover', id: reqId, code: codeEl.value, version: lspVersion, line: pos.line, character: pos.character });
      }, 240);
    });

    editorStage.addEventListener('mouseleave', function () {
      if (hoverTimer) { clearTimeout(hoverTimer); hoverTimer = null; }
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      scheduleHideHover();
    });

    editorStage.addEventListener('mousedown', function (ev) {
      if (ev.button !== 0) return;
      if (ev.ctrlKey || ev.metaKey) {
        var dpos = clientToPos(ev.clientX, ev.clientY, false);
        if (dpos) {
          ev.preventDefault();
          hideComplete();
          hideHover();
          suppressNextContextMenu = true;
          setTimeout(function () { suppressNextContextMenu = false; }, 400);
          requestDefinition(dpos);
          return;
        }
      }
      ev.preventDefault();
      hideComplete();
      hideSig();
      var pos = clientToPos(ev.clientX, ev.clientY, true);
      if (!pos) return;
      var text = codeEl.value;
      var lines = text.split('\n');
      var off = posToOffset(text, pos.line, pos.character);
      codeEl.focus({ preventScroll: true });
      if (ev.detail >= 3) {
        var ls = posToOffset(text, pos.line, 0);
        var le = posToOffset(text, pos.line, (lines[pos.line] || '').length);
        if (le < text.length && text.charCodeAt(le) === 10) le += 1;
        codeEl.setSelectionRange(ls, le, 'forward');
        dragState = { mode: 'line', anchorStart: ls, anchorEnd: le };
      } else if (ev.detail === 2) {
        var wb = wordBoundsAt(lines[pos.line] || '', pos.character);
        var ws = posToOffset(text, pos.line, wb.start);
        var we = posToOffset(text, pos.line, wb.end);
        codeEl.setSelectionRange(ws, we, 'forward');
        dragState = { mode: 'word', anchorStart: ws, anchorEnd: we };
      } else if (ev.shiftKey) {
        var anchor = (codeEl.selectionDirection === 'backward') ? codeEl.selectionEnd : codeEl.selectionStart;
        if (off >= anchor) codeEl.setSelectionRange(anchor, off, 'forward');
        else codeEl.setSelectionRange(off, anchor, 'backward');
        dragState = { mode: 'char', anchorStart: anchor, anchorEnd: anchor };
      } else {
        codeEl.setSelectionRange(off, off, 'none');
        dragState = { mode: 'char', anchorStart: off, anchorEnd: off };
      }
      renderCaretAndSelection(true);
    });

    editorStage.addEventListener('contextmenu', function (ev) {
      if (suppressNextContextMenu) {
        ev.preventDefault();
        suppressNextContextMenu = false;
      }
    });
  }

    addGlobal(window, 'mousemove', function (ev) {
    if (!dragState) return;
    var pos = clientToPos(ev.clientX, ev.clientY, true);
    if (!pos) return;
    var text = codeEl.value;
    var lines = text.split('\n');
    var s, e, dir;
    if (dragState.mode === 'line') {
      var ls = posToOffset(text, pos.line, 0);
      var le = posToOffset(text, pos.line, (lines[pos.line] || '').length);
      if (le < text.length && text.charCodeAt(le) === 10) le += 1;
      if (ls < dragState.anchorStart) { s = ls; e = dragState.anchorEnd; dir = 'backward'; }
      else { s = dragState.anchorStart; e = Math.max(le, dragState.anchorEnd); dir = 'forward'; }
    } else if (dragState.mode === 'word') {
      var wb = wordBoundsAt(lines[pos.line] || '', pos.character);
      var ws = posToOffset(text, pos.line, wb.start);
      var we = posToOffset(text, pos.line, wb.end);
      if (ws < dragState.anchorStart) { s = ws; e = dragState.anchorEnd; dir = 'backward'; }
      else { s = dragState.anchorStart; e = Math.max(we, dragState.anchorEnd); dir = 'forward'; }
    } else {
      var off = posToOffset(text, pos.line, pos.character);
      if (off < dragState.anchorStart) { s = off; e = dragState.anchorStart; dir = 'backward'; }
      else { s = dragState.anchorStart; e = off; dir = 'forward'; }
    }
    codeEl.setSelectionRange(s, e, dir);
    renderCaretAndSelection(true);
  });

  addGlobal(window, 'mouseup', function () {
    dragState = null;
  });

  addGlobal(window, 'scroll', function () {
    hideHover();
    hideComplete();
    hideSig();
  }, { passive: true });

  addGlobal(window, 'resize', function () {
    charMetrics = null;
    measureInlayHints();
    renderCaretAndSelection(false);
  });

  codeEl.addEventListener('focus', function () {
    renderCaretAndSelection(true);
  });

  codeEl.addEventListener('blur', function () {
    renderCaretAndSelection(false);
    setTimeout(function () {
      hideComplete();
      hideSig();
    }, 150);
  });

  addGlobal(document, 'selectionchange', function () {
    if (document.activeElement === codeEl) {
      renderCaretAndSelection(false);
    }
  });

  if (hoverEl) {
    hoverEl.addEventListener('mouseenter', function () {
      hoverPointerInside = true;
      if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
    });
    hoverEl.addEventListener('mouseleave', function () {
      hoverPointerInside = false;
      scheduleHideHover();
    });
  }

  addGlobal(window, 'keydown', function (ev) {
    if (ev.key === 'Control' || ev.key === 'Meta') {
      ctrlKeyDown = true;
      if (editorStage) editorStage.classList.add('ctrl-link-mode');
    }
  });

  addGlobal(window, 'keyup', function (ev) {
    if (ev.key === 'Control' || ev.key === 'Meta') {
      ctrlKeyDown = false;
      ctrlHoverLink = null;
      if (editorStage) editorStage.classList.remove('ctrl-link-mode');
      renderCaretAndSelection(false);
    }
  });

  addGlobal(window, 'blur', function () {
    ctrlKeyDown = false;
    ctrlHoverLink = null;
    dragState = null;
    if (editorStage) editorStage.classList.remove('ctrl-link-mode');
    renderCaretAndSelection(false);
  });

  function handleCompleteKeydown(ev) {
    if (compEl.hidden || compItems.length === 0) return false;
    var lim = compItems.length;
    if (ev.key === 'ArrowDown') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(compSel + 1);
      return true;
    }
    if (ev.key === 'ArrowUp') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(compSel - 1);
      return true;
    }
    if (ev.key === 'PageDown') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(Math.min(lim - 1, compSel + 8));
      return true;
    }
    if (ev.key === 'PageUp') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(Math.max(0, compSel - 8));
      return true;
    }
    if (ev.key === 'Enter' || ev.key === 'Tab') {
      ev.preventDefault();
      ev.stopPropagation();
      applyCompletion(compSel);
      return true;
    }
    if (ev.key === 'Escape') {
      ev.preventDefault();
      ev.stopPropagation();
      hideComplete();
      return true;
    }
    return false;
  }

  if (compEl) {
    compEl.addEventListener('keydown', function (ev) {
      if (handleCompleteKeydown(ev)) codeEl.focus();
    });
  }

  codeEl.addEventListener('keydown', function (ev) {
    if (handleCompleteKeydown(ev)) return;
    if ((ev.ctrlKey || ev.metaKey) && !ev.altKey) {
      var k = ev.key.toLowerCase();
      if (k === 'z' && !ev.shiftKey) {
        ev.preventDefault();
        performUndo();
        return;
      }
      if (k === 'y' || (k === 'z' && ev.shiftKey)) {
        ev.preventDefault();
        performRedo();
        return;
      }
    }
    if (ev.key === 'Escape') {
      hideHover();
      hideSig();
      hideComplete();
      return;
    }
    if ((ev.ctrlKey && ev.code === 'Space') || (ev.altKey && ev.key === 'Escape') || ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'i')) {
      ev.preventDefault();
      requestCompletion('manual');
      return;
    }
    if (ev.key === 'F12') {
      ev.preventDefault();
      requestDefinition(offsetToPos(codeEl.value, codeEl.selectionStart));
      return;
    }
    if ((ev.metaKey || ev.ctrlKey) && ev.key === 'Enter') {
      ev.preventDefault();
      runAction(primaryExecMode());
      return;
    }
    if (ev.key === 'Tab') {
      ev.preventDefault();
      recordHistory(true);
      var start = codeEl.selectionStart;
      var end = codeEl.selectionEnd;
      var val = codeEl.value;
      if (ev.shiftKey) {
        var lineStart = val.lastIndexOf('\n', start - 1) + 1;
        var rm = 0;
        while (rm < 4 && lineStart + rm < val.length && val.charCodeAt(lineStart + rm) === 32) rm += 1;
        if (rm === 0 && lineStart < val.length && val.charCodeAt(lineStart) === 9) rm = 1;
        if (rm > 0) {
          codeEl.value = val.slice(0, lineStart) + val.slice(lineStart + rm);
          codeEl.selectionStart = Math.max(lineStart, start - rm);
          codeEl.selectionEnd = Math.max(lineStart, end - rm);
        }
      } else {
        codeEl.value = val.slice(0, start) + '    ' + val.slice(end);
        codeEl.selectionStart = codeEl.selectionEnd = start + 4;
      }
      recordHistory(true);
      onEditorChanged(false);
      renderCaretAndSelection(true);
      ensureCaretVisible();
      return;
    }
    if (ev.key === 'Enter' && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
      ev.preventDefault();
      recordHistory(true);
      var es = codeEl.selectionStart;
      var ee = codeEl.selectionEnd;
      var evVal = codeEl.value;
      var ls = evVal.lastIndexOf('\n', es - 1) + 1;
      var indent = '';
      var k2 = ls;
      while (k2 < es && (evVal.charCodeAt(k2) === 32 || evVal.charCodeAt(k2) === 9)) {
        indent += evVal.charAt(k2);
        k2 += 1;
      }
      var beforeTrim = evVal.slice(ls, es).replace(/[ \t]+$/, '');
      if (beforeTrim.length > 0 && beforeTrim.charAt(beforeTrim.length - 1) === '\x7b') {
        indent += '    ';
      }
      var insNl = '\n' + indent;
      codeEl.value = evVal.slice(0, es) + insNl + evVal.slice(ee);
      codeEl.selectionStart = codeEl.selectionEnd = es + insNl.length;
      recordHistory(true);
      hideSig();
      onEditorChanged(false);
      renderCaretAndSelection(true);
      ensureCaretVisible();
      return;
    }
    requestAnimationFrame(function () {
      renderCaretAndSelection(true);
      ensureCaretVisible();
    });
  });

  codeEl.addEventListener('keyup', function () {
    renderCaretAndSelection(false);
  });

  function retriggerCurrentView() {
    if (!ready || busy) return;
    if (activeTab === 'inspect') {
      runAction('inspect');
    } else if (activeTab === 'hotspot') {
      runAction('hotspot');
    } else if (activeTab === 'output') {
      runAction(lastOutputMode || 'run');
    }
  }

  exampleEl.addEventListener('change', function () {
    var k = exampleEl.value;
    if (EXAMPLES[k]) {
      recordHistory(true);
      codeEl.value = EXAMPLES[k];
      recordHistory(true);
      hideHover();
      hideComplete();
      hideSig();
      onEditorChanged(true);
      applyExampleSnapshot(k, true);
      retriggerCurrentView();
    }
  });

  btnRun.addEventListener('click', function () { runAction('run'); });
  if (btnTest) btnTest.addEventListener('click', function () { runAction('test'); });
  if (btnBench) btnBench.addEventListener('click', function () { runAction('bench'); });
  if (btnInspect) {
    btnInspect.addEventListener('click', function () {
      switchTab('inspect', true);
      runAction('inspect');
    });
  }
  btnCheck.addEventListener('click', function () { runAction('check'); });
  if (btnLint) btnLint.addEventListener('click', function () { runAction('lint'); });
  if (btnHotspot) btnHotspot.addEventListener('click', function () { runAction('hotspot'); });
  if (btnDownloadC) btnDownloadC.addEventListener('click', function () { runAction('emit-c'); });
  btnFmt.addEventListener('click', function () { runAction('fmt'); });

  if (targetEl) {
    applyDetectedTarget();
    targetEl.addEventListener('change', function () {
      userPickedTarget = true;
      if (activeTab === 'inspect' && ready && !busy) {
        runAction('inspect');
      }
    });
  }
  if (profileEl) {
    syncProfileControls();
    profileEl.addEventListener('change', function () {
      syncProfileControls();
      if (profileEl.value === 'custom' && flagsEl) {
        if (!flagsEl.value.trim()) flagsEl.value = '-O2';
        flagsEl.focus();
      }
      if (activeTab === 'inspect' && ready && !busy) {
        runAction('inspect');
      }
    });
  }
  if (flagsEl) {
    flagsEl.addEventListener('keydown', function (ev) {
      if (ev.key === 'Enter') {
        ev.preventDefault();
        if (activeTab === 'inspect' && ready && !busy) {
          runAction('inspect');
        }
      }
    });
  }

  function wireInspectPaneEvents(pane) {
    if (!pane) return;
    pane.addEventListener('mouseover', function (ev) {
      var row = ev.target && ev.target.closest ? ev.target.closest('.ins-line[data-src-line]') : null;
      var ln = row ? (parseInt(row.getAttribute('data-src-line'), 10) || 0) : 0;
      setGbHoverLine(ln);
    });
    pane.addEventListener('mouseleave', function () {
      setGbHoverLine(0);
    });
    pane.addEventListener('click', function (ev) {
      var row = ev.target && ev.target.closest ? ev.target.closest('.ins-line[data-src-line]') : null;
      if (!row) return;
      var ln = parseInt(row.getAttribute('data-src-line'), 10) || 0;
      if (ln > 0) {
        jumpToRange({ start: { line: ln - 1, character: 0 }, end: { line: ln - 1, character: 0 } });
      }
    });
  }
  wireInspectPaneEvents(inspectBodyEl);
  btnReset.addEventListener('click', function () {
    var k = exampleEl.value;
    recordHistory(true);
    codeEl.value = EXAMPLES[k] || EXAMPLES.hello;
    recordHistory(true);
    hideHover();
    hideComplete();
    hideSig();
    onEditorChanged(true);
    applyExampleSnapshot(k, true);
  });
  btnShare.addEventListener('click', function () {
    var url = window.location.href.split('#')[0] + '#code=' + encodeShare(codeEl.value);
    window.history.replaceState(null, '', url);
    SC_CODE.copyText(url).then(function (ok) {
      setStatus(ok ? 'Share link copied to clipboard' : 'Updated URL hash', 'status-ok');
    });
  });

  function tryLoadLocalBundle() {
    if (!localWasmBuf || !localStdJson || !workerPort) return;
    setStatus('Loading local bundle...', 'status-busy');
    postWorker({ type: 'load-local', wasmBytes: localWasmBuf, stdBundle: localStdJson }, [localWasmBuf]);
    localWasmBuf = null;
  }

  if (pickWasm) {
    pickWasm.addEventListener('change', function () {
      var f = pickWasm.files && pickWasm.files[0];
      if (!f) return;
      f.arrayBuffer().then(function (buf) {
        localWasmBuf = buf;
        setStatus(localStdJson ? 'Loading local bundle...' : 'Loaded super-c.wasm; now select std-bundle.json', 'status-busy');
        tryLoadLocalBundle();
      });
    });
  }
  if (pickStd) {
    pickStd.addEventListener('change', function () {
      var f = pickStd.files && pickStd.files[0];
      if (!f) return;
      f.text().then(function (txt) {
        localStdJson = JSON.parse(txt);
        setStatus(localWasmBuf ? 'Loading local bundle...' : 'Loaded std-bundle.json; now select super-c.wasm', 'status-busy');
        tryLoadLocalBundle();
      });
    });
  }

  loadInitialCode();
  syncTestBenchButtons();
  setBusy(false);
  startWorker();

  return function unmountPlay() {
    mounted = false;
    if (lspSyncTimer) { clearTimeout(lspSyncTimer); lspSyncTimer = null; }
    if (hoverTimer) { clearTimeout(hoverTimer); hoverTimer = null; }
    if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
    if (compTimer) { clearTimeout(compTimer); compTimer = null; }
    if (caretTypingTimer) { clearTimeout(caretTypingTimer); caretTypingTimer = null; }
    for (var gi = 0; gi < globalCleanups.length; gi++) {
      var g = globalCleanups[gi];
      try { g[0].removeEventListener(g[1], g[2], g[3]); } catch (_) {}
    }
    globalCleanups = [];
    if (workerHandle && workerHandle.release) {
      try { workerHandle.release(); } catch (_) {}
    } else if (workerPort) {
      workerPort.onmessage = null;
    }
    workerHandle = null;
    workerPort = null;
    worker = null;
  };
  }

  window.__scUnmountPlay = function () {
    window.__scPlayMounted = false;
    if (activeUnmount) {
      var fn = activeUnmount;
      activeUnmount = null;
      fn();
    }
  };
  window.__scMountPlay = function () {
    window.__scUnmountPlay();
    activeUnmount = mountPlay();
    window.__scPlayMounted = !!activeUnmount;
  };
  if (document.querySelector('.play-shell')) {
    window.__scMountPlay();
  }
})();
)";
}

/// Return the Web Worker + WASI Preview 1 JS shim emitted as `play-worker.js`.
pub(package) const fn play_worker_js() str<'static> {
    return M"((function () {
  'use strict';

  var ENCODER = new TextEncoder();
  var DECODER = new TextDecoder('utf-8');

  var ESUCCESS = 0;
  var EBADF = 8;
  var EEXIST = 20;
  var EINVAL = 28;
  var EISDIR = 31;
  var ENOENT = 44;
  var ENOSYS = 52;
  var ENOTDIR = 54;
  var ENOTEMPTY = 55;

  var FILETYPE_CHAR = 2;
  var FILETYPE_DIR = 3;
  var FILETYPE_REG = 4;

  var OFLAG_CREAT = 1;
  var OFLAG_DIRECTORY = 2;
  var OFLAG_EXCL = 4;
  var OFLAG_TRUNC = 8;
  var FDFLAG_APPEND = 1;

  // Minimal ABI-exact WASI Preview 1 C headers matching `std/rt/libc.spc` so `super-c.wasm`
  // resolves `std` and `ffi` `extern "C"` blocks with zero external sysroot dependency.
  var WASI_SYSROOT_HEADERS = {
    'sysroot/include/errno.h': [
      '#ifndef _SC_WASI_ERRNO_H',
      '#define _SC_WASI_ERRNO_H',
      '#define E2BIG 1',
      '#define EACCES 2',
      '#define EADDRINUSE 3',
      '#define EADDRNOTAVAIL 4',
      '#define EAFNOSUPPORT 5',
      '#define EAGAIN 6',
      '#define EALREADY 7',
      '#define EBADF 8',
      '#define EBADMSG 9',
      '#define EBUSY 10',
      '#define ECANCELED 11',
      '#define ECHILD 12',
      '#define ECONNABORTED 13',
      '#define ECONNREFUSED 14',
      '#define ECONNRESET 15',
      '#define EDEADLK 16',
      '#define EDESTADDRREQ 17',
      '#define EDOM 18',
      '#define EDQUOT 19',
      '#define EEXIST 20',
      '#define EFAULT 21',
      '#define EFBIG 22',
      '#define EHOSTUNREACH 23',
      '#define EIDRM 24',
      '#define EILSEQ 25',
      '#define EINPROGRESS 26',
      '#define EINTR 27',
      '#define EINVAL 28',
      '#define EIO 29',
      '#define EISCONN 30',
      '#define EISDIR 31',
      '#define ELOOP 32',
      '#define EMFILE 33',
      '#define EMLINK 34',
      '#define EMSGSIZE 35',
      '#define EMULTIHOP 36',
      '#define ENAMETOOLONG 37',
      '#define ENETDOWN 38',
      '#define ENETRESET 39',
      '#define ENETUNREACH 40',
      '#define ENFILE 41',
      '#define ENOBUFS 42',
      '#define ENODEV 43',
      '#define ENOENT 44',
      '#define ENOEXEC 45',
      '#define ENOLCK 46',
      '#define ENOLINK 47',
      '#define ENOMEM 48',
      '#define ENOMSG 49',
      '#define ENOPROTOOPT 50',
      '#define ENOSPC 51',
      '#define ENOSYS 52',
      '#define ENOTCONN 53',
      '#define ENOTDIR 54',
      '#define ENOTEMPTY 55',
      '#define ENOTRECOVERABLE 56',
      '#define ENOTSOCK 57',
      '#define ENOTSUP 58',
      '#define ENOTTY 59',
      '#define ENXIO 60',
      '#define EOVERFLOW 61',
      '#define EOWNERDEAD 62',
      '#define EPERM 63',
      '#define EPIPE 64',
      '#define EPROTO 65',
      '#define EPROTONOSUPPORT 66',
      '#define EPROTOTYPE 67',
      '#define ERANGE 68',
      '#define EROFS 69',
      '#define ESPIPE 70',
      '#define ESRCH 71',
      '#define ESTALE 72',
      '#define ETIMEDOUT 73',
      '#define ETXTBSY 74',
      '#define EXDEV 75',
      '#define ENOTCAPABLE 76',
      '#define EOPNOTSUPP ENOTSUP',
      '#define EWOULDBLOCK EAGAIN',
      'extern _Thread_local int errno;',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/fcntl.h': [
      '#ifndef _SC_WASI_FCNTL_H',
      '#define _SC_WASI_FCNTL_H',
      'typedef unsigned int mode_t;',
      '#define O_APPEND 0x0001',
      '#define O_DSYNC 0x0002',
      '#define O_NONBLOCK 0x0004',
      '#define O_RSYNC 0x0008',
      '#define O_SYNC 0x0010',
      '#define O_CREAT (0x0001 << 12)',
      '#define O_DIRECTORY (0x0002 << 12)',
      '#define O_EXCL (0x0004 << 12)',
      '#define O_TRUNC (0x0008 << 12)',
      '#define O_NOFOLLOW (0x01000000)',
      '#define O_EXEC (0x02000000)',
      '#define O_RDONLY (0x04000000)',
      '#define O_SEARCH (0x08000000)',
      '#define O_WRONLY (0x10000000)',
      '#define O_CLOEXEC 0',
      '#define O_TTY_INIT 0',
      '#define O_NOCTTY 0',
      '#define O_RDWR (O_RDONLY | O_WRONLY)',
      '#define O_ACCMODE (O_EXEC | O_RDWR | O_SEARCH)',
      '#define F_GETFD 1',
      '#define F_SETFD 2',
      '#define F_GETFL 3',
      '#define F_SETFL 4',
      '#define FD_CLOEXEC 1',
      '#define AT_EACCESS 0',
      '#define AT_SYMLINK_NOFOLLOW 1',
      '#define AT_SYMLINK_FOLLOW 2',
      '#define AT_REMOVEDIR 4',
      '#define AT_FDCWD (-2)',
      '#define SEEK_SET 0',
      '#define SEEK_CUR 1',
      '#define SEEK_END 2',
      'int open(const char *, int, ...);',
      'int creat(const char *, mode_t);',
      'int fcntl(int, int, ...);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/time.h': [
      '#ifndef _SC_WASI_TIME_H',
      '#define _SC_WASI_TIME_H',
      'typedef long long time_t;',
      'typedef long long clock_t;',
      'struct __clockid;',
      'typedef const struct __clockid *clockid_t;',
      'struct timespec { time_t tv_sec; long tv_nsec; };',
      'struct tm {',
      '  int tm_sec; int tm_min; int tm_hour; int tm_mday; int tm_mon; int tm_year;',
      '  int tm_wday; int tm_yday; int tm_isdst; int __tm_gmtoff; const char *__tm_zone; int __tm_nsec;',
      '};',
      '#define CLOCK_REALTIME 0',
      '#define CLOCK_MONOTONIC 1',
      '#define CLOCK_PROCESS_CPUTIME_ID 2',
      '#define CLOCK_THREAD_CPUTIME_ID 3',
      'int clock_gettime(clockid_t, struct timespec *);',
      'int nanosleep(const struct timespec *, struct timespec *);',
      'time_t time(time_t *);',
      'struct tm *gmtime_r(const time_t *, struct tm *);',
      'struct tm *localtime_r(const time_t *, struct tm *);',
      'time_t mktime(struct tm *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/sys/stat.h': [
      '#ifndef _SC_WASI_SYS_STAT_H',
      '#define _SC_WASI_SYS_STAT_H',
      '#include <time.h>',
      'typedef unsigned int mode_t;',
      'typedef unsigned long long dev_t;',
      'typedef unsigned long long ino_t;',
      'typedef unsigned long long nlink_t;',
      'typedef unsigned int uid_t;',
      'typedef unsigned int gid_t;',
      'typedef long long off_t;',
      'typedef long blksize_t;',
      'typedef long long blkcnt_t;',
      '#define S_IFMT 0170000',
      '#define S_IFIFO 0010000',
      '#define S_IFCHR 0020000',
      '#define S_IFDIR 0040000',
      '#define S_IFBLK 0060000',
      '#define S_IFREG 0100000',
      '#define S_IFLNK 0120000',
      '#define S_IFSOCK 0140000',
      'struct stat {',
      '  dev_t st_dev; ino_t st_ino; nlink_t st_nlink; mode_t st_mode;',
      '  uid_t st_uid; gid_t st_gid; unsigned int __pad0; dev_t st_rdev;',
      '  off_t st_size; blksize_t st_blksize; blkcnt_t st_blocks;',
      '  struct timespec st_atim; struct timespec st_mtim; struct timespec st_ctim;',
      '  long long __reserved[3];',
      '};',
      'int stat(const char *, struct stat *);',
      'int lstat(const char *, struct stat *);',
      'int fstat(int, struct stat *);',
      'int mkdir(const char *, mode_t);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/dirent.h': [
      '#ifndef _SC_WASI_DIRENT_H',
      '#define _SC_WASI_DIRENT_H',
      'typedef struct __dirstream DIR;',
      'struct dirent { unsigned long long d_ino; unsigned char d_type; char d_name[]; };',
      'DIR *opendir(const char *);',
      'struct dirent *readdir(DIR *);',
      'int closedir(DIR *);',
      'void rewinddir(DIR *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/poll.h': [
      '#ifndef _SC_WASI_POLL_H',
      '#define _SC_WASI_POLL_H',
      'typedef unsigned long nfds_t;',
      'struct pollfd { int fd; short events; short revents; };',
      '#define POLLIN 1',
      '#define POLLOUT 2',
      '#define POLLERR 0x1000',
      '#define POLLHUP 0x2000',
      '#define POLLNVAL 0x4000',
      'int poll(struct pollfd *, nfds_t, int);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/stdio.h': [
      '#ifndef _SC_WASI_STDIO_H',
      '#define _SC_WASI_STDIO_H',
      'typedef struct _IO_FILE FILE;',
      'typedef unsigned long size_t;',
      'typedef long ssize_t;',
      'typedef long long off_t;',
      '#define EOF (-1)',
      '#define SEEK_SET 0',
      '#define SEEK_CUR 1',
      '#define SEEK_END 2',
      '#define BUFSIZ 4096',
      'extern FILE *stdin;',
      'extern FILE *stdout;',
      'extern FILE *stderr;',
      'FILE *fopen(const char *, const char *);',
      'int fclose(FILE *);',
      'int fflush(FILE *);',
      'size_t fread(void *, size_t, size_t, FILE *);',
      'size_t fwrite(const void *, size_t, size_t, FILE *);',
      'int fprintf(FILE *, const char *, ...);',
      'int printf(const char *, ...);',
      'int snprintf(char *, size_t, const char *, ...);',
      'int remove(const char *);',
      'int rename(const char *, const char *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/stdlib.h': [
      '#ifndef _SC_WASI_STDLIB_H',
      '#define _SC_WASI_STDLIB_H',
      'typedef unsigned long size_t;',
      'typedef struct { int quot; int rem; } div_t;',
      'typedef struct { long quot; long rem; } ldiv_t;',
      'typedef struct { long long quot; long long rem; } lldiv_t;',
      '#define EXIT_SUCCESS 0',
      '#define EXIT_FAILURE 1',
      '#define RAND_MAX 0x7fffffff',
      'void *malloc(size_t);',
      'void *calloc(size_t, size_t);',
      'void *realloc(void *, size_t);',
      'void free(void *);',
      'void abort(void);',
      'void exit(int);',
      'void _Exit(int);',
      'char *getenv(const char *);',
      'int setenv(const char *, const char *, int);',
      'int unsetenv(const char *);',
      'char *realpath(const char *, char *);',
      'double strtod(const char *, char **);',
      'long strtol(const char *, char **, int);',
      'long long strtoll(const char *, char **, int);',
      'unsigned long long strtoull(const char *, char **, int);',
      'void qsort(void *, size_t, size_t, int (*)(const void *, const void *));',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/string.h': [
      '#ifndef _SC_WASI_STRING_H',
      '#define _SC_WASI_STRING_H',
      'typedef unsigned long size_t;',
      'void *memcpy(void *, const void *, size_t);',
      'void *memmove(void *, const void *, size_t);',
      'void *memset(void *, int, size_t);',
      'int memcmp(const void *, const void *, size_t);',
      'void *memchr(const void *, int, size_t);',
      'size_t strlen(const char *);',
      'int strcmp(const char *, const char *);',
      'int strncmp(const char *, const char *, size_t);',
      'char *strerror(int);',
      'char *strdup(const char *);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/unistd.h': [
      '#ifndef _SC_WASI_UNISTD_H',
      '#define _SC_WASI_UNISTD_H',
      'typedef unsigned long size_t;',
      'typedef long ssize_t;',
      'typedef long long off_t;',
      '#define STDIN_FILENO 0',
      '#define STDOUT_FILENO 1',
      '#define STDERR_FILENO 2',
      '#define F_OK 0',
      '#define R_OK 4',
      '#define W_OK 2',
      '#define X_OK 1',
      '#define SEEK_SET 0',
      '#define SEEK_CUR 1',
      '#define SEEK_END 2',
      'ssize_t read(int, void *, size_t);',
      'ssize_t write(int, const void *, size_t);',
      'ssize_t pread(int, void *, size_t, off_t);',
      'ssize_t pwrite(int, const void *, size_t, off_t);',
      'off_t lseek(int, off_t, int);',
      'int close(int);',
      'int fsync(int);',
      'int unlink(const char *);',
      'int rmdir(const char *);',
      'int isatty(int);',
      'char *getcwd(char *, size_t);',
      'int chdir(const char *);',
      'int access(const char *, int);',
      'ssize_t readlink(const char *, char *, size_t);',
      'int symlink(const char *, const char *);',
      'int link(const char *, const char *);',
      'int ftruncate(int, off_t);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/math.h': [
      '#ifndef _SC_WASI_MATH_H',
      '#define _SC_WASI_MATH_H',
      'double sin(double); double cos(double); double tan(double);',
      'double asin(double); double acos(double); double atan(double); double atan2(double, double);',
      'double sinh(double); double cosh(double); double tanh(double);',
      'double exp(double); double exp2(double); double expm1(double);',
      'double log(double); double log2(double); double log10(double); double log1p(double);',
      'double pow(double, double); double sqrt(double); double cbrt(double); double hypot(double, double);',
      'double fabs(double); double floor(double); double ceil(double); double trunc(double); double round(double);',
      'double fmod(double, double); double remainder(double, double); double copysign(double, double);',
      'double scalbn(double, int); double ldexp(double, int); double frexp(double, int *); double modf(double, double *);',
      'double fmin(double, double); double fmax(double, double); double fma(double, double, double);',
      'float sinf(float); float cosf(float); float tanf(float); float sqrtf(float); float fabsf(float);',
      'float powf(float, float); float expf(float); float logf(float); float floorf(float); float ceilf(float);',
      'float truncf(float); float roundf(float); float fmodf(float, float); float atan2f(float, float);',
      'float scalbnf(float, int); float copysignf(float, float);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/locale.h': [
      '#ifndef _SC_WASI_LOCALE_H',
      '#define _SC_WASI_LOCALE_H',
      'struct lconv {',
      '  char *decimal_point; char *thousands_sep; char *grouping; char *int_curr_symbol;',
      '  char *currency_symbol; char *mon_decimal_point; char *mon_thousands_sep; char *mon_grouping;',
      '  char *positive_sign; char *negative_sign; char int_frac_digits; char frac_digits;',
      '  char p_cs_precedes; char p_sep_by_space; char n_cs_precedes; char n_sep_by_space;',
      '  char p_sign_posn; char n_sign_posn; char int_p_cs_precedes; char int_p_sep_by_space;',
      '  char int_n_cs_precedes; char int_n_sep_by_space; char int_p_sign_posn; char int_n_sign_posn;',
      '};',
      'char *setlocale(int, const char *);',
      'struct lconv *localeconv(void);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/signal.h': [
      '#ifndef _SC_WASI_SIGNAL_H',
      '#define _SC_WASI_SIGNAL_H',
      '#define SIGINT 2',
      '#define SIGTERM 15',
      '#define SIGABRT 6',
      'int raise(int);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/wasi/api.h': [
      '#ifndef _SC_WASI_API_H',
      '#define _SC_WASI_API_H',
      'typedef unsigned short __wasi_errno_t;',
      'typedef unsigned long __wasi_size_t;',
      '__wasi_errno_t __wasi_random_get(unsigned char *buf, __wasi_size_t buf_len);',
      '__wasi_errno_t __wasi_sched_yield(void);',
      '#endif',
      ''
    ].join('\n'),
    'sysroot/include/wasi/libc-environ.h': [
      '#ifndef _SC_WASI_LIBC_ENVIRON_H',
      '#define _SC_WASI_LIBC_ENVIRON_H',
      'extern char **environ;',
      '#endif',
      ''
    ].join('\n')
  };

  function normPath(base, rel) {
    var raw = rel;
    if (!raw || raw.length === 0) return base || '/';
    if (raw[0] !== '/') {
      raw = (base === '/' ? '/' : base + '/') + raw;
    }
    var parts = raw.split('/');
    var out = [];
    for (var i = 0; i < parts.length; i++) {
      var p = parts[i];
      if (!p || p === '.') continue;
      if (p === '..') {
        if (out.length > 0) out.pop();
      } else {
        out.push(p);
      }
    }
    return '/' + out.join('/');
  }

  function dirnameOf(p) {
    if (p === '/') return '/';
    var idx = p.lastIndexOf('/');
    return idx <= 0 ? '/' : p.slice(0, idx);
  }

  function MemFS() {
    this.nextIno = 2n;
    this.nodes = new Map();
    var now = BigInt(Date.now()) * 1000000n;
    this.nodes.set('/', { kind: 'dir', ino: 1n, mtime: now });
  }

  MemFS.prototype.mkdirp = function (path) {
    var p = normPath('/', path);
    if (this.nodes.has(p)) return;
    var parts = p.split('/').filter(Boolean);
    var cur = '';
    var now = BigInt(Date.now()) * 1000000n;
    for (var i = 0; i < parts.length; i++) {
      cur += '/' + parts[i];
      if (!this.nodes.has(cur)) {
        this.nodes.set(cur, { kind: 'dir', ino: this.nextIno++, mtime: now });
      }
    }
  };

  MemFS.prototype.writeText = function (path, text) {
    this.writeBytes(path, ENCODER.encode(text));
  };

  MemFS.prototype.writeBytes = function (path, bytes) {
    var p = normPath('/', path);
    var dir = dirnameOf(p);
    this.mkdirp(dir);
    var copy = new Uint8Array(bytes.length);
    copy.set(bytes);
    var existing = this.nodes.get(p);
    var ino = existing ? existing.ino : this.nextIno++;
    this.nodes.set(p, { kind: 'file', ino: ino, data: copy, mtime: BigInt(Date.now()) * 1000000n });
  };

  MemFS.prototype.readBytes = function (path) {
    var n = this.nodes.get(normPath('/', path));
    return n && n.kind === 'file' ? n.data : null;
  };

  MemFS.prototype.readText = function (path) {
    var b = this.readBytes(path);
    return b ? DECODER.decode(b) : null;
  };

  MemFS.prototype.removeTree = function (prefix) {
    var p = normPath('/', prefix);
    var slash = p === '/' ? '/' : p + '/';
    var del = [];
    this.nodes.forEach(function (_, k) {
      if (k === p || k.indexOf(slash) === 0) del.push(k);
    });
    for (var i = 0; i < del.length; i++) {
      if (del[i] !== '/') this.nodes.delete(del[i]);
    }
  };

  MemFS.prototype.listChildren = function (dirPath) {
    var p = normPath('/', dirPath);
    var prefix = p === '/' ? '/' : p + '/';
    var out = [];
    this.nodes.forEach(function (node, k) {
      if (k === p || k.indexOf(prefix) !== 0) return;
      var rest = k.slice(prefix.length);
      if (rest.indexOf('/') === -1 && rest.length > 0) {
        out.push({ name: rest, node: node });
      }
    });
    out.sort(function (a, b) { return a.name < b.name ? -1 : a.name > b.name ? 1 : 0; });
    return out;
  };

  function WasiExit(code) {
    this.code = code;
  }

  function isSharedBuf(buf) {
    return typeof SharedArrayBuffer !== 'undefined' && buf instanceof SharedArrayBuffer;
  }

  function readUlebJs(bytes, st) {
    var r = 0;
    var sh = 0;
    for (;;) {
      var b = bytes[st.p++];
      r |= (b & 0x7f) << sh;
      if ((b & 0x80) === 0) return r >>> 0;
      sh += 7;
    }
  }

  function parseMemoryImport(bytes) {
    if (!bytes || bytes.length < 8) return null;
    var st = { p: 8 };
    while (st.p < bytes.length) {
      var id = bytes[st.p++];
      var len = readUlebJs(bytes, st);
      var end = st.p + len;
      if (id === 2) {
        var count = readUlebJs(bytes, st);
        for (var i = 0; i < count; i++) {
          var mlen = readUlebJs(bytes, st);
          var mod = DECODER.decode(bytes.subarray(st.p, st.p + mlen));
          st.p += mlen;
          var nlen = readUlebJs(bytes, st);
          var name = DECODER.decode(bytes.subarray(st.p, st.p + nlen));
          st.p += nlen;
          var kind = bytes[st.p++];
          if (kind === 0) {
            readUlebJs(bytes, st);
          } else if (kind === 1) {
            st.p++;
            var tfl = readUlebJs(bytes, st);
            readUlebJs(bytes, st);
            if (tfl & 1) readUlebJs(bytes, st);
          } else if (kind === 2) {
            var mfl = readUlebJs(bytes, st);
            var initial = readUlebJs(bytes, st);
            var maximum = (mfl & 1) ? readUlebJs(bytes, st) : undefined;
            var shared = (mfl & 2) !== 0;
            if (mod === 'env' && name === 'memory') {
              return { initial: initial, maximum: maximum, shared: shared };
            }
          } else if (kind === 3) {
            st.p += 2;
          }
        }
        return null;
      }
      st.p = end;
    }
    return null;
  }

  function moduleHasThreadSpawn(mod) {
    if (!mod || typeof WebAssembly.Module.imports !== 'function') return false;
    var imps = WebAssembly.Module.imports(mod);
    for (var i = 0; i < imps.length; i++) {
      if (imps[i].module === 'wasi' && imps[i].name === 'thread-spawn') return true;
    }
    return false;
  }

  function moduleImportsMemory(mod) {
    if (!mod || typeof WebAssembly.Module.imports !== 'function') return false;
    var imps = WebAssembly.Module.imports(mod);
    for (var i = 0; i < imps.length; i++) {
      if (imps[i].module === 'env' && imps[i].name === 'memory') return true;
    }
    return false;
  }

  function snapshotMemFs(fs) {
    var out = [];
    fs.nodes.forEach(function (node, path) {
      if (node.kind === 'file') {
        out.push([path, 1, node.data, node.ino, node.mtime]);
      } else {
        out.push([path, 0, null, node.ino, node.mtime]);
      }
    });
    return out;
  }

  var POOL_MAX = 32;
  var POOL_HDR = 4;
  var POOL_STRIDE = 4;
  var SLOT_UNINIT = 0;
  var SLOT_IDLE = 1;
  var SLOT_CLAIMING = 2;
  var SLOT_BUSY = 3;
  var SLOT_REBIND = 4;
  var SLOT_DEAD = 5;
  var IO_BUF_BYTES = 1048576;

  var THREAD_WORKER_SRC = [
    '(function(){',
    '  var DEC = new TextDecoder();',
    '  var ENC = new TextEncoder();',
    '  var POOL_MAX = 32, POOL_HDR = 4, POOL_STRIDE = 4;',
    '  var SLOT_IDLE = 1, SLOT_CLAIMING = 2, SLOT_BUSY = 3, SLOT_REBIND = 4, SLOT_DEAD = 5;',
    '  var cachedMod = null, cachedMemory = null, cachedInst = null;',
    '  var poolBuf = null, pool = null, workerUrl = null;',
    '  var currentRunId = 0, currentArgs = [], currentEnvList = [], currentFsSnap = [], currentIoBuf = null;',
    '  var ioHdr = null, ioBytes = null;',
    '  var encArgs = [], encEnv = [];',
    '  var nodes = new Map(), fds = new Map(), nextFd = 4, currentTid = 0;',
    '  function dv() { return new DataView(cachedMemory.buffer); }',
    '  function u8() { return new Uint8Array(cachedMemory.buffer); }',
    '  function rstr(p, l) { return DEC.decode(u8().slice(p, p + l)); }',
    '  function norm(p) {',
    '    var parts = p.split("/"), st = [];',
    '    for (var i = 0; i < parts.length; i++) {',
    '      var s = parts[i]; if (!s || s === ".") continue;',
    '      if (s === "..") { if (st.length) st.pop(); } else st.push(s);',
    '    }',
    '    return "/" + st.join("/");',
    '  }',
    '  function resolve(dirfd, p, l) {',
    '    var e = fds.get(dirfd); if (!e || !e.path) return null;',
    '    var rel = rstr(p, l);',
    '    return norm((e.path === "/" ? "/" : e.path + "/") + rel);',
    '  }',
    '  function wstat(ptr, n) {',
    '    var v = dv();',
    '    v.setBigUint64(ptr + 0, 1n, true); v.setBigUint64(ptr + 8, BigInt(n.ino || 1), true);',
    '    v.setUint8(ptr + 16, n.kind === "dir" ? 3 : 4); v.setBigUint64(ptr + 24, 1n, true);',
    '    v.setBigUint64(ptr + 32, BigInt(n.kind === "file" ? n.data.length : 0), true);',
    '    v.setBigUint64(ptr + 40, BigInt(n.mtime || 0), true);',
    '    v.setBigUint64(ptr + 48, BigInt(n.mtime || 0), true);',
    '    v.setBigUint64(ptr + 56, BigInt(n.mtime || 0), true);',
    '  }',
    '  function writeSharedStdio(fd, bytes) {',
    '    if (!ioHdr || !ioBytes || !bytes || bytes.length === 0) return;',
    '    while (Atomics.compareExchange(ioHdr, 0, 0, 1) !== 0) {}',
    '    try {',
    '      var tail = Atomics.load(ioHdr, 1);',
    '      var need = 5 + bytes.length;',
    '      if (tail + need <= ioBytes.length) {',
    '        ioBytes[tail] = fd & 0xff;',
    '        ioBytes[tail + 1] = bytes.length & 0xff;',
    '        ioBytes[tail + 2] = (bytes.length >>> 8) & 0xff;',
    '        ioBytes[tail + 3] = (bytes.length >>> 16) & 0xff;',
    '        ioBytes[tail + 4] = (bytes.length >>> 24) & 0xff;',
    '        ioBytes.set(bytes, tail + 5);',
    '        Atomics.store(ioHdr, 1, tail + need);',
    '      } else {',
    '        var avail = ioBytes.length - tail - 5;',
    '        if (avail > 0) {',
    '          ioBytes[tail] = fd & 0xff;',
    '          ioBytes[tail + 1] = avail & 0xff;',
    '          ioBytes[tail + 2] = (avail >>> 8) & 0xff;',
    '          ioBytes[tail + 3] = (avail >>> 16) & 0xff;',
    '          ioBytes[tail + 4] = (avail >>> 24) & 0xff;',
    '          ioBytes.set(bytes.subarray(0, avail), tail + 5);',
    '          Atomics.store(ioHdr, 1, tail + 5 + avail);',
    '          Atomics.add(ioHdr, 2, bytes.length - avail);',
    '        } else {',
    '          Atomics.add(ioHdr, 2, bytes.length);',
    '        }',
    '      }',
    '    } finally {',
    '      Atomics.store(ioHdr, 0, 0);',
    '    }',
    '  }',
    '  function nestedThreadSpawn(startArg) {',
    '    if (!pool) return -1;',
    '    var tid = Atomics.add(pool, 0, 1) + 1;',
    '    var arg32 = startArg | 0;',
    '    var created = Math.min(Atomics.load(pool, 1), POOL_MAX);',
    '    for (var s = 0; s < created; s++) {',
    '      var b = POOL_HDR + s * POOL_STRIDE;',
    '      if (Atomics.load(pool, b + 3) === currentRunId && Atomics.compareExchange(pool, b, SLOT_IDLE, SLOT_CLAIMING) === SLOT_IDLE) {',
    '        if (Atomics.load(pool, b + 3) === currentRunId) {',
    '          Atomics.store(pool, b + 1, tid);',
    '          Atomics.store(pool, b + 2, arg32);',
    '          Atomics.store(pool, b, SLOT_BUSY);',
    '          Atomics.notify(pool, b, 1);',
    '          return tid;',
    '        }',
    '        Atomics.store(pool, b, SLOT_IDLE);',
    '        Atomics.notify(pool, b, 1);',
    '      }',
    '    }',
    '    if (workerUrl && typeof Worker !== "undefined") {',
    '      try {',
    '        var nw = new Worker(workerUrl);',
    '        nw.postMessage({',
    '          type: "oneshot", poolBuf: poolBuf, workerUrl: workerUrl, runId: currentRunId,',
    '          mod: cachedMod, memory: cachedMemory, tid: tid, startArg: arg32,',
    '          args: currentArgs, envList: currentEnvList, fsSnap: currentFsSnap, ioBuf: currentIoBuf',
    '        });',
    '        return tid;',
    '      } catch (_) {}',
    '    }',
    '    return -1;',
    '  }',
    '  var wasi = {',
    '    args_sizes_get: function(ap, sp) { var v = dv(); v.setUint32(ap, encArgs.length, true); var tot = 0; for (var i=0;i<encArgs.length;i++) tot += encArgs[i].length; v.setUint32(sp, tot, true); return 0; },',
    '    args_get: function(ap, bp) { var v = dv(), m = u8(), o = bp; for (var i=0;i<encArgs.length;i++) { v.setUint32(ap+i*4, o, true); m.set(encArgs[i], o); o += encArgs[i].length; } return 0; },',
    '    environ_sizes_get: function(cp, sp) { var v = dv(); v.setUint32(cp, encEnv.length, true); var tot = 0; for (var i=0;i<encEnv.length;i++) tot += encEnv[i].length; v.setUint32(sp, tot, true); return 0; },',
    '    environ_get: function(ep, bp) { var v = dv(), m = u8(), o = bp; for (var i=0;i<encEnv.length;i++) { v.setUint32(ep+i*4, o, true); m.set(encEnv[i], o); o += encEnv[i].length; } return 0; },',
    '    clock_time_get: function(cid, _pr, tp) { var ns = BigInt(Math.round((cid === 0 ? Date.now() : performance.now()) * 1000000)); dv().setBigUint64(tp, ns, true); return 0; },',
    '    random_get: function(bp, bl) { var m = u8(), tmp = new Uint8Array(Math.min(bl, 65536)); for (var o=0;o<bl;o+=tmp.length) { var ch = tmp.subarray(0, Math.min(tmp.length, bl-o)); crypto.getRandomValues(ch); m.set(ch, bp+o); } return 0; },',
    '    sched_yield: function() { return 0; },',
    '    proc_exit: function(code) { if (code !== 0) { writeSharedStdio(2, ENC.encode("worker " + currentTid + " proc_exit(" + code + ")\\n")); if (pool) Atomics.store(pool, 3, 1); } throw { __wasiExit: true, code: code }; },',
    '    poll_oneoff: function(_i,_o,_n,np) { dv().setUint32(np, 0, true); return 0; },',
    '    fd_prestat_get: function(fd, bp) { var e = fds.get(fd); if (!e || e.kind !== "preopen") return 8; var v = dv(); v.setUint8(bp, 0); v.setUint32(bp+4, ENC.encode(e.path).length, true); return 0; },',
    '    fd_prestat_dir_name: function(fd, pp, pl) { var e = fds.get(fd); if (!e || e.kind !== "preopen") return 8; u8().set(ENC.encode(e.path).subarray(0, pl), pp); return 0; },',
    '    fd_fdstat_get: function(fd, bp) { var e = fds.get(fd); if (!e) return 8; var v = dv(); v.setUint8(bp, e.kind === "stdio" ? 2 : (e.kind === "file" ? 4 : 3)); v.setUint16(bp+2, 0, true); v.setBigUint64(bp+8, 0xffffffffn, true); v.setBigUint64(bp+16, 0xffffffffn, true); return 0; },',
    '    fd_fdstat_set_flags: function() { return 0; },',
    '    fd_filestat_get: function(fd, bp) { var e = fds.get(fd); if (!e) return 8; if (e.kind === "stdio") { wstat(bp, { kind: "file", data: new Uint8Array(0), ino: fd, mtime: 0 }); return 0; } var n = nodes.get(e.path); if (!n) return 44; wstat(bp, n); return 0; },',
    '    fd_close: function(fd) { fds.delete(fd); return 0; },',
    '    fd_sync: function() { return 0; },',
    '    fd_seek: function(fd, off, wh, np) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var n = nodes.get(e.path); var sz = n ? n.data.length : 0; var d = Number(off); var p = wh === 0 ? d : (wh === 1 ? e.pos + d : sz + d); if (p < 0) return 28; e.pos = p; dv().setBigUint64(np, BigInt(p), true); return 0; },',
    '    fd_read: function(fd, iovs, n, outp) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var nd = nodes.get(e.path); if (!nd) return 8; var v = dv(), m = u8(), tot = 0; for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); var k = Math.min(l, Math.max(0, nd.data.length - e.pos)); if (k > 0) { m.set(nd.data.subarray(e.pos, e.pos+k), p); e.pos += k; tot += k; } } v.setUint32(outp, tot, true); return 0; },',
    '    fd_pread: function(fd, iovs, n, off, outp) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var nd = nodes.get(e.path); if (!nd) return 8; var v = dv(), m = u8(), pos = Number(off), tot = 0; for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); var k = Math.min(l, Math.max(0, nd.data.length - pos)); if (k > 0) { m.set(nd.data.subarray(pos, pos+k), p); pos += k; tot += k; } } v.setUint32(outp, tot, true); return 0; },',
    '    fd_write: function(fd, iovs, n, outp) { var e = fds.get(fd); if (!e) return 8; var v = dv(), m = u8(), tot = 0; for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); if (l > 0) { var chunk = m.slice(p, p+l); if (e.kind === "stdio") { if (e.fd === 1 || e.fd === 2) writeSharedStdio(e.fd, chunk); } else if (e.kind === "file") { var nd = nodes.get(e.path); if (nd) { var end = e.pos + l; if (end > nd.data.length) { var nb = new Uint8Array(end); nb.set(nd.data); nd.data = nb; } nd.data.set(chunk, e.pos); e.pos = end; } } } tot += l; } v.setUint32(outp, tot, true); return 0; },',
    '    fd_pwrite: function(fd, iovs, n, off, outp) { var e = fds.get(fd); if (!e || e.kind !== "file") return 8; var v = dv(), m = u8(), pos = Number(off), tot = 0, nd = nodes.get(e.path); for (var i=0;i<n;i++) { var p = v.getUint32(iovs+i*8, true), l = v.getUint32(iovs+i*8+4, true); if (nd) { var chunk = m.slice(p, p+l); var end = pos + l; if (end > nd.data.length) { var nb = new Uint8Array(end); nb.set(nd.data); nd.data = nb; } nd.data.set(chunk, pos); pos = end; } tot += l; } v.setUint32(outp, tot, true); return 0; },',
    '    fd_readdir: function(fd, bp, bl, ck, outp) { dv().setUint32(outp, 0, true); return 0; },',
    '    fd_renumber: function(a, b) { var e = fds.get(a); if (!e) return 8; fds.set(b, e); fds.delete(a); return 0; },',
    '    path_open: function(dirfd, _df, pp, pl, oflags, _rb, _ri, _ff, outp) { var full = resolve(dirfd, pp, pl); if (!full) return 8; var nd = nodes.get(full); if (!nd) { if (oflags & 1) { nd = { kind: "file", data: new Uint8Array(0), ino: nextFd + 1000, mtime: 0 }; nodes.set(full, nd); } else return 44; } if ((oflags & 2) && nd.kind !== "dir") return 54; if ((oflags & 8) && nd.kind === "file") nd.data = new Uint8Array(0); var fd = nextFd++; fds.set(fd, { kind: nd.kind, path: full, pos: 0, flags: 0 }); dv().setUint32(outp, fd, true); return 0; },',
    '    path_filestat_get: function(dirfd, _fl, pp, pl, bp) { var full = resolve(dirfd, pp, pl); if (!full) return 8; var nd = nodes.get(full); if (!nd) return 44; wstat(bp, nd); return 0; },',
    '    path_filestat_set_times: function() { return 0; },',
    '    path_create_directory: function(dirfd, pp, pl) { var full = resolve(dirfd, pp, pl); if (!full) return 8; if (!nodes.has(full)) nodes.set(full, { kind: "dir", ino: nextFd + 1000, mtime: 0 }); return 0; },',
    '    path_unlink_file: function(dirfd, pp, pl) { var full = resolve(dirfd, pp, pl); if (!full) return 8; nodes.delete(full); return 0; },',
    '    path_remove_directory: function(dirfd, pp, pl) { var full = resolve(dirfd, pp, pl); if (!full) return 8; nodes.delete(full); return 0; },',
    '    path_rename: function(od, op, ol, nd, np, nl) { var s = resolve(od, op, ol), t = resolve(nd, np, nl); if (!s || !t) return 8; var node = nodes.get(s); if (!node) return 44; nodes.set(t, node); nodes.delete(s); return 0; },',
    '    path_readlink: function() { return 28; },',
    '    path_link: function() { return 52; },',
    '    path_symlink: function() { return 52; }',
    '  };',
    '  function applyBind(d) {',
    '    if (d.poolBuf) { poolBuf = d.poolBuf; pool = new Int32Array(poolBuf); }',
    '    if (d.workerUrl) workerUrl = d.workerUrl;',
    '    currentRunId = d.runId || 0;',
    '    currentArgs = d.args || [];',
    '    currentEnvList = d.envList || [];',
    '    currentFsSnap = d.fsSnap || [];',
    '    currentIoBuf = d.ioBuf || null;',
    '    ioHdr = currentIoBuf ? new Int32Array(currentIoBuf, 0, 4) : null;',
    '    ioBytes = currentIoBuf ? new Uint8Array(currentIoBuf, 16) : null;',
    '    encArgs = currentArgs.map(function(s){ return ENC.encode(s + "\\0"); });',
    '    encEnv = currentEnvList.map(function(s){ return ENC.encode(s + "\\0"); });',
    '    nodes = new Map();',
    '    for (var i = 0; i < currentFsSnap.length; i++) {',
    '      var e = currentFsSnap[i];',
    '      nodes.set(e[0], e[1] === 1 ? { kind: "file", data: e[2], ino: e[3], mtime: e[4] } : { kind: "dir", ino: e[3], mtime: e[4] });',
    '    }',
    '    fds = new Map();',
    '    fds.set(0, { kind: "stdio", fd: 0 });',
    '    fds.set(1, { kind: "stdio", fd: 1 });',
    '    fds.set(2, { kind: "stdio", fd: 2 });',
    '    fds.set(3, { kind: "preopen", path: "/", pos: 0, flags: 0 });',
    '    nextFd = 4;',
    '    if (d.mod !== cachedMod || d.memory !== cachedMemory || !cachedInst) {',
    '      cachedMod = d.mod;',
    '      cachedMemory = d.memory;',
    '      cachedInst = new WebAssembly.Instance(cachedMod, { env: { memory: cachedMemory }, wasi_snapshot_preview1: wasi, wasi: { "thread-spawn": nestedThreadSpawn } });',
    '    }',
    '  }',
    '  function runTask(tid, startArg) {',
    '    currentTid = tid;',
    '    try {',
    '      cachedInst.exports.wasi_thread_start(tid, startArg);',
    '      currentTid = 0;',
    '      return true;',
    '    } catch (err) {',
    '      currentTid = 0;',
    '      if (err && err.__wasiExit && err.code === 0) return true;',
    '      if (!(err && err.__wasiExit)) {',
    '        writeSharedStdio(2, ENC.encode("worker " + tid + " trap: " + String(err) + "\\n"));',
    '        if (pool) Atomics.store(pool, 3, 1);',
    '      }',
    '      return false;',
    '    }',
    '  }',
    '  self.onmessage = function(ev) {',
    '    var d = ev.data;',
    '    try {',
    '      applyBind(d);',
    '    } catch (err) {',
    '      writeSharedStdio(2, ENC.encode("worker init error: " + String(err) + "\\n"));',
    '      if (pool) Atomics.store(pool, 3, 1);',
    '      if (d.type === "bind" && pool) Atomics.store(pool, POOL_HDR + d.slot * POOL_STRIDE, SLOT_DEAD);',
    '      else self.close();',
    '      return;',
    '    }',
    '    if (d.type === "oneshot") {',
    '      runTask(d.tid, d.startArg);',
    '      self.close();',
    '      return;',
    '    }',
    '    var base = POOL_HDR + d.slot * POOL_STRIDE;',
    '    Atomics.store(pool, base + 3, currentRunId);',
    '    Atomics.store(pool, base, SLOT_BUSY);',
    '    if (!runTask(d.tid, d.startArg)) {',
    '      Atomics.store(pool, base, SLOT_DEAD);',
    '      return;',
    '    }',
    '    Atomics.store(pool, base, SLOT_IDLE);',
    '    for (;;) {',
    '      var st = Atomics.load(pool, base);',
    '      if (st === SLOT_BUSY) {',
    '        var ntid = Atomics.load(pool, base + 1);',
    '        var narg = Atomics.load(pool, base + 2);',
    '        if (!runTask(ntid, narg)) {',
    '          Atomics.store(pool, base, SLOT_DEAD);',
    '          return;',
    '        }',
    '        Atomics.store(pool, base, SLOT_IDLE);',
    '        continue;',
    '      }',
    '      if (st === SLOT_REBIND || st === SLOT_DEAD) return;',
    '      if (st === SLOT_CLAIMING) { Atomics.wait(pool, base, SLOT_CLAIMING); continue; }',
    '      Atomics.wait(pool, base, SLOT_IDLE);',
    '    }',
    '  };',
    '})();'
  ].join('\n');

  var threadWorkerBlobUrl = null;
  function getThreadWorkerUrl() {
    if (!threadWorkerBlobUrl && typeof Blob !== 'undefined' && typeof URL !== 'undefined' && typeof URL.createObjectURL === 'function') {
      threadWorkerBlobUrl = URL.createObjectURL(new Blob([THREAD_WORKER_SRC], { type: 'application/javascript' }));
    }
    return threadWorkerBlobUrl;
  }

  var threadPool = {
    poolBuf: null,
    pool: null,
    workers: [],
    nextRunId: 0
  };

  function ensureThreadPool() {
    if (!threadPool.poolBuf && typeof SharedArrayBuffer !== 'undefined') {
      threadPool.poolBuf = new SharedArrayBuffer((POOL_HDR + POOL_MAX * POOL_STRIDE) * 4);
      threadPool.pool = new Int32Array(threadPool.poolBuf);
      threadPool.workers = new Array(POOL_MAX);
    }
    return threadPool;
  }

  function resetThreadPool() {
    for (var i = 0; i < threadPool.workers.length; i++) {
      if (threadPool.workers[i]) {
        try { threadPool.workers[i].terminate(); } catch (_) {}
        threadPool.workers[i] = null;
      }
    }
    threadPool.workers = [];
    threadPool.poolBuf = null;
    threadPool.pool = null;
  }

  function createWasiInstance(module, fs, args, envList, stdinText) {
    var memory = null;
    var stdoutChunks = [];
    var stderrChunks = [];
    var ioBuf = null;
    var ioHdr = null;
    var ioBytes = null;
    var activePool = null;
    var stdinBytes = stdinText ? ENCODER.encode(stdinText) : new Uint8Array(0);
    var stdinPos = 0;

    function drainWorkerIo() {
      if (!ioHdr || !ioBytes) return;
      while (Atomics.compareExchange(ioHdr, 0, 0, 1) !== 0) {}
      try {
        var tail = Atomics.load(ioHdr, 1);
        var pos = 0;
        while (pos + 5 <= tail) {
          var wfd = ioBytes[pos];
          var wlen = (ioBytes[pos + 1] | (ioBytes[pos + 2] << 8) | (ioBytes[pos + 3] << 16) | (ioBytes[pos + 4] << 24)) >>> 0;
          pos += 5;
          if (pos + wlen > tail) break;
          if (wlen > 0) {
            var copy = ioBytes.slice(pos, pos + wlen);
            if (wfd === 1) stdoutChunks.push(copy);
            else if (wfd === 2) stderrChunks.push(copy);
          }
          pos += wlen;
        }
        Atomics.store(ioHdr, 1, 0);
      } finally {
        Atomics.store(ioHdr, 0, 0);
      }
    }
    var fds = new Map();
    fds.set(0, { kind: 'stdio', fd: 0 });
    fds.set(1, { kind: 'stdio', fd: 1 });
    fds.set(2, { kind: 'stdio', fd: 2 });
    fds.set(3, { kind: 'preopen', path: '/', pos: 0, flags: 0 });
    var nextFd = 4;

    function dv() { return new DataView(memory.buffer); }
    function u8() { return new Uint8Array(memory.buffer); }

    function readStr(ptr, len) {
      var slice = u8().subarray(ptr, ptr + len);
      return DECODER.decode(isSharedBuf(memory.buffer) ? slice.slice() : slice);
    }

    function writeFilestat(bufPtr, node) {
      var v = dv();
      v.setBigUint64(bufPtr + 0, 1n, true);
      v.setBigUint64(bufPtr + 8, node.ino, true);
      v.setUint8(bufPtr + 16, node.kind === 'dir' ? FILETYPE_DIR : FILETYPE_REG);
      v.setBigUint64(bufPtr + 24, 1n, true);
      v.setBigUint64(bufPtr + 32, BigInt(node.kind === 'file' ? node.data.length : 0), true);
      v.setBigUint64(bufPtr + 40, node.mtime, true);
      v.setBigUint64(bufPtr + 48, node.mtime, true);
      v.setBigUint64(bufPtr + 56, node.mtime, true);
    }

    function resolveFromDir(dirfd, pathPtr, pathLen) {
      var entry = fds.get(dirfd);
      if (!entry || (entry.kind !== 'preopen' && entry.kind !== 'dir')) return null;
      var rel = readStr(pathPtr, pathLen);
      return normPath(entry.path, rel);
    }

    var encArgs = args.map(function (a) { return ENCODER.encode(a + '\0'); });
    var encEnv = envList.map(function (e) { return ENCODER.encode(e + '\0'); });

    function writeIo(fd, iovsPtr, iovsLen, offset, useOffset, nwrittenPtr) {
      var entry = fds.get(fd);
      if (!entry) return EBADF;
      var v = dv();
      var mem = u8();
      var total = 0;
      if (entry.kind === 'stdio') {
        drainWorkerIo();
        for (var i = 0; i < iovsLen; i++) {
          var ptr = v.getUint32(iovsPtr + i * 8, true);
          var len = v.getUint32(iovsPtr + i * 8 + 4, true);
          if (len > 0) {
            var slice = mem.slice(ptr, ptr + len);
            if (fd === 1) stdoutChunks.push(slice);
            else if (fd === 2) stderrChunks.push(slice);
            total += len;
          }
        }
        v.setUint32(nwrittenPtr, total, true);
        return ESUCCESS;
      }
      if (entry.kind !== 'file') return EISDIR;
      var node = fs.nodes.get(entry.path);
      if (!node || node.kind !== 'file') return EBADF;
      var pos = useOffset ? Number(offset) : ((entry.flags & FDFLAG_APPEND) ? node.data.length : entry.pos);
      for (var j = 0; j < iovsLen; j++) {
        var bptr = v.getUint32(iovsPtr + j * 8, true);
        var blen = v.getUint32(iovsPtr + j * 8 + 4, true);
        if (blen === 0) continue;
        var end = pos + blen;
        if (end > node.data.length) {
          var grown = new Uint8Array(end);
          grown.set(node.data);
          node.data = grown;
        }
        node.data.set(mem.subarray(bptr, bptr + blen), pos);
        pos += blen;
        total += blen;
      }
      node.mtime = BigInt(Date.now()) * 1000000n;
      if (!useOffset) entry.pos = pos;
      v.setUint32(nwrittenPtr, total, true);
      return ESUCCESS;
    }

    function readIo(fd, iovsPtr, iovsLen, offset, useOffset, nreadPtr) {
      var entry = fds.get(fd);
      if (!entry) return EBADF;
      var v = dv();
      if (entry.kind === 'stdio') {
        var mem0 = u8();
        var tot0 = 0;
        if (fd === 0) {
          for (var s0 = 0; s0 < iovsLen; s0++) {
            var p0 = v.getUint32(iovsPtr + s0 * 8, true);
            var l0 = v.getUint32(iovsPtr + s0 * 8 + 4, true);
            if (l0 === 0 || stdinPos >= stdinBytes.length) continue;
            var n0 = Math.min(l0, stdinBytes.length - stdinPos);
            mem0.set(stdinBytes.subarray(stdinPos, stdinPos + n0), p0);
            stdinPos += n0;
            tot0 += n0;
          }
        }
        v.setUint32(nreadPtr, tot0, true);
        return ESUCCESS;
      }
      if (entry.kind !== 'file') return EISDIR;
      var node = fs.nodes.get(entry.path);
      if (!node || node.kind !== 'file') return EBADF;
      var mem = u8();
      var pos = useOffset ? Number(offset) : entry.pos;
      var total = 0;
      for (var i = 0; i < iovsLen; i++) {
        var ptr = v.getUint32(iovsPtr + i * 8, true);
        var len = v.getUint32(iovsPtr + i * 8 + 4, true);
        if (len === 0 || pos >= node.data.length) continue;
        var n = Math.min(len, node.data.length - pos);
        mem.set(node.data.subarray(pos, pos + n), ptr);
        pos += n;
        total += n;
      }
      if (!useOffset) entry.pos = pos;
      v.setUint32(nreadPtr, total, true);
      return ESUCCESS;
    }

    var wasi = {
      args_sizes_get: function (argcPtr, bufSizePtr) {
        var v = dv();
        v.setUint32(argcPtr, encArgs.length, true);
        var sum = 0;
        for (var i = 0; i < encArgs.length; i++) sum += encArgs[i].length;
        v.setUint32(bufSizePtr, sum, true);
        return ESUCCESS;
      },
      args_get: function (argvPtr, argvBufPtr) {
        var v = dv();
        var mem = u8();
        var off = argvBufPtr;
        for (var i = 0; i < encArgs.length; i++) {
          v.setUint32(argvPtr + i * 4, off, true);
          mem.set(encArgs[i], off);
          off += encArgs[i].length;
        }
        return ESUCCESS;
      },
      environ_sizes_get: function (cntPtr, bufSizePtr) {
        var v = dv();
        v.setUint32(cntPtr, encEnv.length, true);
        var sum = 0;
        for (var i = 0; i < encEnv.length; i++) sum += encEnv[i].length;
        v.setUint32(bufSizePtr, sum, true);
        return ESUCCESS;
      },
      environ_get: function (envPtr, envBufPtr) {
        var v = dv();
        var mem = u8();
        var off = envBufPtr;
        for (var i = 0; i < encEnv.length; i++) {
          v.setUint32(envPtr + i * 4, off, true);
          mem.set(encEnv[i], off);
          off += encEnv[i].length;
        }
        return ESUCCESS;
      },
      clock_time_get: function (clockId, _precision, timePtr) {
        var ns;
        if (typeof performance !== 'undefined' && typeof performance.now === 'function') {
          if (clockId === 0) {
            var origin = typeof performance.timeOrigin === 'number' ? performance.timeOrigin : Date.now() - performance.now();
            ns = BigInt(Math.round((origin + performance.now()) * 1000000));
          } else {
            ns = BigInt(Math.round(performance.now() * 1000000));
          }
        } else {
          ns = BigInt(Date.now()) * 1000000n;
        }
        dv().setBigUint64(timePtr, ns, true);
        return ESUCCESS;
      },
      random_get: function (bufPtr, bufLen) {
        var dst = u8().subarray(bufPtr, bufPtr + bufLen);
        if (typeof crypto !== 'undefined' && crypto.getRandomValues) {
          if (isSharedBuf(memory.buffer)) {
            var tmp = new Uint8Array(Math.min(bufLen, 65536));
            for (var soff = 0; soff < bufLen; soff += tmp.length) {
              var chunk = tmp.subarray(0, Math.min(tmp.length, bufLen - soff));
              crypto.getRandomValues(chunk);
              dst.set(chunk, soff);
            }
          } else {
            for (var off = 0; off < bufLen; off += 65536) {
              crypto.getRandomValues(dst.subarray(off, Math.min(off + 65536, bufLen)));
            }
          }
        } else {
          for (var i = 0; i < bufLen; i++) dst[i] = (Math.random() * 256) | 0;
        }
        return ESUCCESS;
      },
      sched_yield: function () { return ESUCCESS; },
      proc_exit: function (code) { throw new WasiExit(code); },
      poll_oneoff: function (inPtr, outPtr, nsubs, neventsPtr) {
        var v = dv();
        var outCount = 0;
        for (var i = 0; i < nsubs; i++) {
          var sub = inPtr + i * 48;
          var udata = v.getBigUint64(sub + 0, true);
          var tag = v.getUint8(sub + 8);
          var ev = outPtr + outCount * 32;
          if (tag === 0) {
            v.setBigUint64(ev + 0, udata, true);
            v.setUint16(ev + 8, 0, true);
            v.setUint8(ev + 10, 0);
            outCount += 1;
          } else if (tag === 1) {
            var pfd = v.getUint32(sub + 16, true);
            if (pfd === 0 && stdinPos < stdinBytes.length) {
              v.setBigUint64(ev + 0, udata, true);
              v.setUint16(ev + 8, 0, true);
              v.setUint8(ev + 10, 1);
              v.setBigUint64(ev + 16, BigInt(stdinBytes.length - stdinPos), true);
              v.setUint16(ev + 24, 0, true);
              outCount += 1;
            }
          }
        }
        v.setUint32(neventsPtr, outCount, true);
        return ESUCCESS;
      },
      fd_prestat_get: function (fd, bufPtr) {
        var entry = fds.get(fd);
        if (!entry || entry.kind !== 'preopen') return EBADF;
        var v = dv();
        v.setUint8(bufPtr, 0);
        v.setUint32(bufPtr + 4, ENCODER.encode(entry.path).length, true);
        return ESUCCESS;
      },
      fd_prestat_dir_name: function (fd, pathPtr, pathLen) {
        var entry = fds.get(fd);
        if (!entry || entry.kind !== 'preopen') return EBADF;
        var b = ENCODER.encode(entry.path);
        u8().set(b.subarray(0, pathLen), pathPtr);
        return ESUCCESS;
      },
      fd_fdstat_get: function (fd, bufPtr) {
        var entry = fds.get(fd);
        if (!entry) return EBADF;
        var v = dv();
        var ftype = entry.kind === 'stdio' ? FILETYPE_CHAR : (entry.kind === 'file' ? FILETYPE_REG : FILETYPE_DIR);
        v.setUint8(bufPtr + 0, ftype);
        v.setUint16(bufPtr + 2, entry.flags || 0, true);
        v.setBigUint64(bufPtr + 8, 0x1fffffffn, true);
        v.setBigUint64(bufPtr + 16, 0x1fffffffn, true);
        return ESUCCESS;
      },
      fd_fdstat_set_flags: function (fd, flags) {
        var entry = fds.get(fd);
        if (!entry) return EBADF;
        entry.flags = flags;
        return ESUCCESS;
      },
      fd_filestat_get: function (fd, bufPtr) {
        var entry = fds.get(fd);
        if (!entry) return EBADF;
        if (entry.kind === 'stdio') {
          writeFilestat(bufPtr, { kind: 'file', ino: BigInt(fd + 1), data: new Uint8Array(0), mtime: 0n });
          dv().setUint8(bufPtr + 16, FILETYPE_CHAR);
          return ESUCCESS;
        }
        var node = fs.nodes.get(entry.path);
        if (!node) return ENOENT;
        writeFilestat(bufPtr, node);
        return ESUCCESS;
      },
      fd_close: function (fd) {
        if (!fds.has(fd)) return EBADF;
        if (fd > 3) fds.delete(fd);
        return ESUCCESS;
      },
      fd_sync: function (fd) { return fds.has(fd) ? ESUCCESS : EBADF; },
      fd_renumber: function (fromFd, toFd) {
        var entry = fds.get(fromFd);
        if (!entry) return EBADF;
        fds.set(toFd, entry);
        fds.delete(fromFd);
        return ESUCCESS;
      },
      fd_read: function (fd, iovsPtr, iovsLen, nreadPtr) {
        return readIo(fd, iovsPtr, iovsLen, 0n, false, nreadPtr);
      },
      fd_pread: function (fd, iovsPtr, iovsLen, offset, nreadPtr) {
        return readIo(fd, iovsPtr, iovsLen, offset, true, nreadPtr);
      },
      fd_write: function (fd, iovsPtr, iovsLen, nwrittenPtr) {
        return writeIo(fd, iovsPtr, iovsLen, 0n, false, nwrittenPtr);
      },
      fd_pwrite: function (fd, iovsPtr, iovsLen, offset, nwrittenPtr) {
        return writeIo(fd, iovsPtr, iovsLen, offset, true, nwrittenPtr);
      },
      fd_seek: function (fd, offset, whence, newOffPtr) {
        var entry = fds.get(fd);
        if (!entry || entry.kind !== 'file') return EBADF;
        var node = fs.nodes.get(entry.path);
        if (!node) return EBADF;
        var base = whence === 0 ? 0 : whence === 1 ? entry.pos : node.data.length;
        var next = base + Number(offset);
        if (next < 0) return EINVAL;
        entry.pos = next;
        dv().setBigUint64(newOffPtr, BigInt(next), true);
        return ESUCCESS;
      },
      fd_readdir: function (fd, bufPtr, bufLen, cookie, bufusedPtr) {
        var entry = fds.get(fd);
        if (!entry || (entry.kind !== 'dir' && entry.kind !== 'preopen')) return EBADF;
        var children = fs.listChildren(entry.path);
        var v = dv();
        var mem = u8();
        var idx = Number(cookie);
        var off = 0;
        for (var i = idx; i < children.length; i++) {
          var ch = children[i];
          var nb = ENCODER.encode(ch.name);
          var recLen = 24 + nb.length;
          if (off + 24 > bufLen) {
            off = bufLen;
            break;
          }
          v.setBigUint64(bufPtr + off + 0, BigInt(i + 1), true);
          v.setBigUint64(bufPtr + off + 8, ch.node.ino, true);
          v.setUint32(bufPtr + off + 16, nb.length, true);
          v.setUint8(bufPtr + off + 20, ch.node.kind === 'dir' ? FILETYPE_DIR : FILETYPE_REG);
          var copyLen = Math.min(nb.length, bufLen - (off + 24));
          mem.set(nb.subarray(0, copyLen), bufPtr + off + 24);
          off += 24 + copyLen;
          if (copyLen < nb.length) break;
        }
        v.setUint32(bufusedPtr, off, true);
        return ESUCCESS;
      },
      path_open: function (dirfd, _dirflags, pathPtr, pathLen, oflags, _rBase, _rInh, fdflags, fdOutPtr) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) {
          if (!(oflags & OFLAG_CREAT)) return ENOENT;
          var parent = fs.nodes.get(dirnameOf(full));
          if (!parent || parent.kind !== 'dir') return ENOENT;
          node = { kind: 'file', ino: fs.nextIno++, data: new Uint8Array(0), mtime: BigInt(Date.now()) * 1000000n };
          fs.nodes.set(full, node);
        } else {
          if ((oflags & OFLAG_CREAT) && (oflags & OFLAG_EXCL)) return EEXIST;
          if ((oflags & OFLAG_DIRECTORY) && node.kind !== 'dir') return ENOTDIR;
          if ((oflags & OFLAG_TRUNC) && node.kind === 'file') {
            node.data = new Uint8Array(0);
            node.mtime = BigInt(Date.now()) * 1000000n;
          }
        }
        var fd = nextFd++;
        fds.set(fd, { kind: node.kind === 'dir' ? 'dir' : 'file', path: full, pos: 0, flags: fdflags });
        dv().setUint32(fdOutPtr, fd, true);
        return ESUCCESS;
      },
      path_filestat_get: function (dirfd, _flags, pathPtr, pathLen, bufPtr) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        writeFilestat(bufPtr, node);
        return ESUCCESS;
      },
      path_filestat_set_times: function (dirfd, _flags, pathPtr, pathLen, _atim, mtim, _fstFlags) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        if (mtim) node.mtime = mtim;
        return ESUCCESS;
      },
      path_create_directory: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        if (fs.nodes.has(full)) return EEXIST;
        var parent = fs.nodes.get(dirnameOf(full));
        if (!parent || parent.kind !== 'dir') return ENOENT;
        fs.nodes.set(full, { kind: 'dir', ino: fs.nextIno++, mtime: BigInt(Date.now()) * 1000000n });
        return ESUCCESS;
      },
      path_remove_directory: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        if (node.kind !== 'dir') return ENOTDIR;
        if (fs.listChildren(full).length > 0) return ENOTEMPTY;
        fs.nodes.delete(full);
        return ESUCCESS;
      },
      path_unlink_file: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        var node = fs.nodes.get(full);
        if (!node) return ENOENT;
        if (node.kind === 'dir') return EISDIR;
        fs.nodes.delete(full);
        return ESUCCESS;
      },
      path_rename: function (oldDirfd, oldPtr, oldLen, newDirfd, newPtr, newLen) {
        var src = resolveFromDir(oldDirfd, oldPtr, oldLen);
        var dst = resolveFromDir(newDirfd, newPtr, newLen);
        if (src === null || dst === null) return EBADF;
        var node = fs.nodes.get(src);
        if (!node) return ENOENT;
        fs.nodes.set(dst, node);
        fs.nodes.delete(src);
        return ESUCCESS;
      },
      path_readlink: function (dirfd, pathPtr, pathLen) {
        var full = resolveFromDir(dirfd, pathPtr, pathLen);
        if (full === null) return EBADF;
        return fs.nodes.has(full) ? EINVAL : ENOENT;
      },
      path_link: function () { return ENOSYS; },
      path_symlink: function () { return ENOSYS; }
    };

    var importObj = { wasi_snapshot_preview1: wasi };
    var overflowWorkers = [];
    if (moduleImportsMemory(module)) {
      var spec = module.__scMemSpec || { initial: 256, maximum: 32768, shared: typeof SharedArrayBuffer !== 'undefined' };
      memory = new WebAssembly.Memory(spec);
      importObj.env = { memory: memory };
    }
    if (moduleHasThreadSpawn(module)) {
      var fsSnap = null;
      var runId = 0;
      if (memory && isSharedBuf(memory.buffer) && typeof SharedArrayBuffer !== 'undefined') {
        activePool = ensureThreadPool();
        runId = ++activePool.nextRunId;
        Atomics.store(activePool.pool, 2, runId);
        Atomics.store(activePool.pool, 3, 0);
        ioBuf = new SharedArrayBuffer(IO_BUF_BYTES);
        ioHdr = new Int32Array(ioBuf, 0, 4);
        ioBytes = new Uint8Array(ioBuf, 16);
      }
      importObj.wasi = {
        'thread-spawn': function (startArg) {
          var url = getThreadWorkerUrl();
          if (!url || !memory || !isSharedBuf(memory.buffer) || !activePool || typeof Worker === 'undefined') return -1;
          var p = activePool.pool;
          var tid = Atomics.add(p, 0, 1) + 1;
          var arg32 = startArg | 0;
          var created = Math.min(Atomics.load(p, 1), POOL_MAX);
          // Fast path: reuse an idle worker already bound to this runId.
          for (var s = 0; s < created; s++) {
            var base = POOL_HDR + s * POOL_STRIDE;
            if (Atomics.load(p, base + 3) === runId && Atomics.compareExchange(p, base, SLOT_IDLE, SLOT_CLAIMING) === SLOT_IDLE) {
              if (Atomics.load(p, base + 3) === runId) {
                Atomics.store(p, base + 1, tid);
                Atomics.store(p, base + 2, arg32);
                Atomics.store(p, base, SLOT_BUSY);
                Atomics.notify(p, base, 1);
                return tid;
              }
              Atomics.store(p, base, SLOT_IDLE);
              Atomics.notify(p, base, 1);
            }
          }
          if (!fsSnap) fsSnap = snapshotMemFs(fs);
          // Rebind path: wake an idle worker from a previous run and rebind via postMessage.
          for (var r = 0; r < created; r++) {
            var rbase = POOL_HDR + r * POOL_STRIDE;
            if (activePool.workers[r] && Atomics.compareExchange(p, rbase, SLOT_IDLE, SLOT_REBIND) === SLOT_IDLE) {
              try {
                activePool.workers[r].postMessage({
                  type: 'bind',
                  slot: r,
                  poolBuf: activePool.poolBuf,
                  workerUrl: url,
                  runId: runId,
                  mod: module,
                  memory: memory,
                  tid: tid,
                  startArg: arg32,
                  args: args,
                  envList: envList,
                  fsSnap: fsSnap,
                  ioBuf: ioBuf
                });
                Atomics.notify(p, rbase, 1);
                return tid;
              } catch (_) {
                Atomics.store(p, rbase, SLOT_DEAD);
              }
            }
          }
          // Growth path: spawn a new persistent pooled worker into an uninitialized or dead slot.
          for (var g = 0; g < POOL_MAX; g++) {
            var gbase = POOL_HDR + g * POOL_STRIDE;
            var curSt = Atomics.load(p, gbase);
            if ((curSt === SLOT_UNINIT || curSt === SLOT_DEAD) && Atomics.compareExchange(p, gbase, curSt, SLOT_REBIND) === curSt) {
              if (activePool.workers[g]) {
                try { activePool.workers[g].terminate(); } catch (_) {}
                activePool.workers[g] = null;
              }
              for (;;) {
                var oldC = Atomics.load(p, 1);
                if (oldC > g) break;
                if (Atomics.compareExchange(p, 1, oldC, g + 1) === oldC) break;
              }
              try {
                var w = new Worker(url);
                activePool.workers[g] = w;
                w.postMessage({
                  type: 'bind',
                  slot: g,
                  poolBuf: activePool.poolBuf,
                  workerUrl: url,
                  runId: runId,
                  mod: module,
                  memory: memory,
                  tid: tid,
                  startArg: arg32,
                  args: args,
                  envList: envList,
                  fsSnap: fsSnap,
                  ioBuf: ioBuf
                });
                return tid;
              } catch (_) {
                Atomics.store(p, gbase, SLOT_UNINIT);
                return -1;
              }
            }
          }
          // Overflow fallback: spawn a one-shot worker when all pool slots are busy.
          try {
            var ow = new Worker(url);
            overflowWorkers.push(ow);
            ow.postMessage({
              type: 'oneshot',
              poolBuf: activePool.poolBuf,
              workerUrl: url,
              runId: runId,
              mod: module,
              memory: memory,
              tid: tid,
              startArg: arg32,
              args: args,
              envList: envList,
              fsSnap: fsSnap,
              ioBuf: ioBuf
            });
            return tid;
          } catch (_) {
            return -1;
          }
        }
      };
    }
    var inst = new WebAssembly.Instance(module, importObj);
    if (!memory) memory = inst.exports.memory;

    function hasWorkerError() {
      return !!(activePool && activePool.pool && Atomics.load(activePool.pool, 3) !== 0);
    }

    function terminateWorkers() {
      for (var wi = 0; wi < overflowWorkers.length; wi++) {
        try { overflowWorkers[wi].terminate(); } catch (_) {}
      }
      overflowWorkers.length = 0;
      resetThreadPool();
    }

    function joinChunks(chunks) {
      var len = 0;
      for (var i = 0; i < chunks.length; i++) len += chunks[i].length;
      var buf = new Uint8Array(len);
      var off = 0;
      for (var j = 0; j < chunks.length; j++) {
        buf.set(chunks[j], off);
        off += chunks[j].length;
      }
      return DECODER.decode(buf);
    }

    function takeStdout() {
      drainWorkerIo();
      var s = joinChunks(stdoutChunks);
      stdoutChunks.length = 0;
      return s;
    }

    function takeStderr() {
      drainWorkerIo();
      var s = joinChunks(stderrChunks);
      stderrChunks.length = 0;
      return s;
    }

    return {
      inst: inst,
      takeStdout: takeStdout,
      takeStderr: takeStderr,
      drainWorkerIo: drainWorkerIo,
      hasWorkerError: hasWorkerError,
      terminateWorkers: terminateWorkers
    };
  }

  function runWasmSync(module, fs, args, envList, stdinText) {
    var w = createWasiInstance(module, fs, args, envList, stdinText);
    var exitCode = 0;
    var trapMsg = '';
    var trapped = false;
    try {
      w.inst.exports._start();
    } catch (err) {
      if (err instanceof WasiExit) {
        exitCode = err.code;
      } else {
        trapMsg = '\nRuntime trap: ' + String(err) + '\n';
        exitCode = 1;
        trapped = true;
      }
    } finally {
      if (w.drainWorkerIo) w.drainWorkerIo();
      if (trapped || (w.hasWorkerError && w.hasWorkerError())) {
        if (w.terminateWorkers) w.terminateWorkers();
        if (exitCode === 0) exitCode = 1;
      }
    }
    return {
      exitCode: exitCode,
      stdout: w.takeStdout(),
      stderr: w.takeStderr() + trapMsg
    };
  }

  function frameLsp(obj) {
    var s = JSON.stringify(obj);
    var b = ENCODER.encode(s);
    return 'Content-Length: ' + b.length + '\r\n\r\n' + s;
  }

  function parseLspFrames(text) {
    var bytes = ENCODER.encode(text || '');
    var out = [];
    var pos = 0;
    while (pos < bytes.length) {
      var sep = -1;
      for (var i = pos; i + 3 < bytes.length; i++) {
        if (bytes[i] === 13 && bytes[i + 1] === 10 && bytes[i + 2] === 13 && bytes[i + 3] === 10) {
          sep = i;
          break;
        }
      }
      if (sep < 0) break;
      var hdr = DECODER.decode(bytes.subarray(pos, sep));
      var m = /content-length:\s*(\d+)/i.exec(hdr);
      if (!m) break;
      var len = parseInt(m[1], 10);
      var start = sep + 4;
      if (start + len > bytes.length) break;
      try {
        out.push(JSON.parse(DECODER.decode(bytes.subarray(start, start + len))));
      } catch (_) {}
      pos = start + len;
    }
    return out;
  }

  function createLspClient(compilerModule, fs, baseEnv) {
    var uri = 'file:///work/main.spc';
    var nextId = 1;
    var opened = false;
    var docVersion = 0;
    var docText = '';
    var lastDiags = [];
    var persistent = null;

    function initPersistent() {
      if (persistent !== null) return persistent;
      var w = createWasiInstance(compilerModule, fs, ['super-c', 'lsp', '--target=wasm', '--step'], baseEnv, '');
      var exp = w.inst.exports;
      if (typeof exp.sc_lsp_step !== 'function' || typeof exp.sc_lsp_alloc !== 'function' || typeof exp.sc_lsp_free !== 'function') {
        persistent = false;
        return false;
      }
      var initRc = 0;
      try {
        exp._start();
      } catch (err) {
        if (err instanceof WasiExit) initRc = err.code;
        else { persistent = false; return false; }
      }
      if (initRc !== 0) {
        persistent = false;
        return false;
      }
      w.takeStdout();
      w.takeStderr();
      persistent = { w: w, exp: exp };
      stepSend({
        jsonrpc: '2.0',
        id: nextId++,
        method: 'initialize',
        params: { rootUri: 'file:///work', capabilities: {} }
      });
      stepSend({ jsonrpc: '2.0', method: 'initialized', params: {} });
      return persistent;
    }

    function stepSend(obj) {
      var p = persistent;
      var payload = ENCODER.encode(JSON.stringify(obj));
      var ptr = p.exp.sc_lsp_alloc(payload.length);
      if (!ptr) return [];
      new Uint8Array(p.exp.memory.buffer, ptr, payload.length).set(payload);
      p.w.takeStdout();
      p.exp.sc_lsp_step(ptr, payload.length);
      p.exp.sc_lsp_free(ptr);
      var frames = parseLspFrames(p.w.takeStdout());
      for (var i = 0; i < frames.length; i++) {
        if (frames[i].method === 'textDocument/publishDiagnostics' && frames[i].params && frames[i].params.uri === uri) {
          lastDiags = frames[i].params.diagnostics || [];
        }
      }
      return frames;
    }

    function findReply(frames, id) {
      for (var i = 0; i < frames.length; i++) {
        if (frames[i].id === id) return frames[i];
      }
      return null;
    }

    function runBatch(code, extraReqs) {
      fs.writeText('/work/main.spc', code);
      var seq = [
        { jsonrpc: '2.0', id: 1, method: 'initialize', params: { rootUri: 'file:///work', capabilities: {} } },
        { jsonrpc: '2.0', method: 'initialized', params: {} },
        { jsonrpc: '2.0', method: 'textDocument/didOpen', params: { textDocument: { uri: uri, languageId: 'super-c', version: 1, text: code } } }
      ];
      for (var i = 0; i < extraReqs.length; i++) seq.push(extraReqs[i]);
      seq.push({ jsonrpc: '2.0', id: 999999, method: 'shutdown', params: null });
      seq.push({ jsonrpc: '2.0', method: 'exit', params: null });
      var stdin = seq.map(frameLsp).join('');
      var res = runWasmSync(compilerModule, fs, ['super-c', 'lsp', '--target=wasm'], baseEnv, stdin);
      var frames = parseLspFrames(res.stdout);
      for (var f = 0; f < frames.length; f++) {
        if (frames[f].method === 'textDocument/publishDiagnostics' && frames[f].params && frames[f].params.uri === uri) {
          lastDiags = frames[f].params.diagnostics || [];
        }
      }
      return frames;
    }

    function ensureDoc(code, version) {
      if (typeof code !== 'string') return;
      if (opened && code === docText) return;
      fs.writeText('/work/main.spc', code);
      docVersion = version || (docVersion + 1);
      docText = code;
      if (!opened) {
        opened = true;
        stepSend({
          jsonrpc: '2.0',
          method: 'textDocument/didOpen',
          params: { textDocument: { uri: uri, languageId: 'super-c', version: docVersion, text: code } }
        });
      } else {
        stepSend({
          jsonrpc: '2.0',
          method: 'textDocument/didChange',
          params: { textDocument: { uri: uri, version: docVersion }, contentChanges: [{ text: code }] }
        });
      }
    }

    function sync(code, version, wantTokens, wantHints) {
      var t0 = Date.now();
      var lines = (code || '').split('\n').length;
      if (typeof code === 'string' && !opened) fs.writeText('/work/main.spc', code);
      var p = initPersistent();
      var semTokens = null;
      var hints = null;
      if (p) {
        ensureDoc(code, version);
        if (wantTokens) {
          var tid = nextId++;
          var tf = stepSend({ jsonrpc: '2.0', id: tid, method: 'textDocument/semanticTokens/full', params: { textDocument: { uri: uri } } });
          var tr = findReply(tf, tid);
          semTokens = tr && tr.result && tr.result.data ? tr.result.data : [];
        }
        if (wantHints) {
          var hid = nextId++;
          var hf = stepSend({
            jsonrpc: '2.0',
            id: hid,
            method: 'textDocument/inlayHint',
            params: { textDocument: { uri: uri }, range: { start: { line: 0, character: 0 }, end: { line: lines, character: 0 } } }
          });
          var hr = findReply(hf, hid);
          hints = hr && Array.isArray(hr.result) ? hr.result : [];
        }
        return { diagnostics: lastDiags, semanticTokens: semTokens, inlayHints: hints, persistent: true, ms: Date.now() - t0 };
      }
      var reqs = [];
      if (wantTokens) reqs.push({ jsonrpc: '2.0', id: 2, method: 'textDocument/semanticTokens/full', params: { textDocument: { uri: uri } } });
      if (wantHints) reqs.push({ jsonrpc: '2.0', id: 3, method: 'textDocument/inlayHint', params: { textDocument: { uri: uri }, range: { start: { line: 0, character: 0 }, end: { line: lines, character: 0 } } } });
      var bf = runBatch(code, reqs);
      var btr = findReply(bf, 2);
      var bhr = findReply(bf, 3);
      return {
        diagnostics: lastDiags,
        semanticTokens: btr && btr.result && btr.result.data ? btr.result.data : [],
        inlayHints: bhr && Array.isArray(bhr.result) ? bhr.result : [],
        persistent: false,
        ms: Date.now() - t0
      };
    }

    function query(method, code, version, params) {
      var t0 = Date.now();
      if (typeof code === 'string' && !opened) fs.writeText('/work/main.spc', code);
      var p = initPersistent();
      if (p) {
        ensureDoc(code, version);
        var qid = nextId++;
        var qf = stepSend({ jsonrpc: '2.0', id: qid, method: method, params: params });
        var qr = findReply(qf, qid);
        return { result: qr ? qr.result : null, ms: Date.now() - t0 };
      }
      var bf = runBatch(code, [{ jsonrpc: '2.0', id: 2, method: method, params: params }]);
      var br = findReply(bf, 2);
      return { result: br ? br.result : null, ms: Date.now() - t0 };
    }

    return {
      sync: sync,
      hover: function (code, version, line, character) {
        var r = query('textDocument/hover', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        return { hover: r.result, ms: r.ms };
      },
      complete: function (code, version, line, character) {
        var r = query('textDocument/completion', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        var items = Array.isArray(r.result) ? r.result : (r.result && Array.isArray(r.result.items) ? r.result.items : []);
        return { items: items, ms: r.ms };
      },
      signatureHelp: function (code, version, line, character) {
        var r = query('textDocument/signatureHelp', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        return { sig: r.result, ms: r.ms };
      },
      definition: function (code, version, line, character) {
        var r = query('textDocument/definition', code, version, { textDocument: { uri: uri }, position: { line: line, character: character } });
        return { location: r.result, ms: r.ms };
      },
      format: function (code, version) {
        var r = query('textDocument/formatting', code, version, { textDocument: { uri: uri }, options: { tabSize: 4, insertSpaces: true } });
        return { edits: r.result, ms: r.ms };
      }
    };
  }

  function decodeBase64(b64) {
    if (typeof atob === 'function') {
      var bin = atob(b64);
      var out = new Uint8Array(bin.length);
      for (var i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
      return out;
    }
    if (typeof Buffer !== 'undefined') {
      var buf = Buffer.from(b64, 'base64');
      return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
    }
    return new Uint8Array(0);
  }

  function computeCacheNamespace(wasmBuf, stdObj) {
    var bytes = new Uint8Array(wasmBuf);
    var h = 2166136261 >>> 0;
    var step = Math.max(1, Math.floor(bytes.length / 4096));
    for (var i = 0; i < bytes.length; i += step) {
      h = Math.imul(h ^ bytes[i], 16777619) >>> 0;
    }
    var keys = Object.keys(stdObj || {}).sort();
    var sh = 2166136261 >>> 0;
    for (var ki = 0; ki < keys.length; ki++) {
      var k = keys[ki];
      var s = stdObj[k] || '';
      sh = Math.imul(sh ^ s.length, 16777619) >>> 0;
      var sstep = Math.max(1, Math.floor(s.length / 32));
      for (var si = 0; si < s.length; si += sstep) {
        sh = Math.imul(sh ^ s.charCodeAt(si), 16777619) >>> 0;
      }
    }
    return 'v2_' + bytes.length + '_' + keys.length + '_' + h.toString(16) + '_' + sh.toString(16);
  }

  function openCacheDb() {
    if (typeof indexedDB === 'undefined') return Promise.resolve(null);
    return new Promise(function (resolve) {
      try {
        var req = indexedDB.open('super-c-play-cache-v1', 1);
        req.onupgradeneeded = function () {
          var db = req.result;
          if (!db.objectStoreNames.contains('files')) {
            db.createObjectStore('files', { keyPath: 'k' });
          }
        };
        req.onsuccess = function () { resolve(req.result); };
        req.onerror = function () { resolve(null); };
      } catch (_) {
        resolve(null);
      }
    });
  }

  function idbLoadNamespace(db, ns) {
    if (!db || !ns) return Promise.resolve({});
    return new Promise(function (resolve) {
      try {
        var tx = db.transaction('files', 'readonly');
        var store = tx.objectStore('files');
        var req = store.getAll();
        req.onsuccess = function () {
          var prefix = ns + '|';
          var out = {};
          var rows = req.result || [];
          for (var i = 0; i < rows.length; i++) {
            var r = rows[i];
            if (r && typeof r.k === 'string' && r.k.indexOf(prefix) === 0 && r.v) {
              out[r.k.slice(prefix.length)] = r.v instanceof Uint8Array ? r.v : new Uint8Array(r.v);
            }
          }
          resolve(out);
        };
        req.onerror = function () { resolve({}); };
      } catch (_) {
        resolve({});
      }
    });
  }

  function idbSaveEntries(db, ns, entries) {
    if (!db || !ns || !entries || !entries.length) return;
    try {
      var tx = db.transaction('files', 'readwrite');
      var store = tx.objectStore('files');
      var prefix = ns + '|';
      for (var i = 0; i < entries.length; i++) {
        store.put({ k: prefix + entries[i][0], v: entries[i][1] });
      }
    } catch (_) {}
  }

  function createSession(compilerModule, stdBundle, seedCache) {
    var fs = new MemFS();
    fs.mkdirp('/work');
    fs.mkdirp('/tmp');
    fs.mkdirp('/tmp/cache');
    fs.writeText('/work/build.toml', 'bin = "main"\nroot = "main.spc"\n');
    var hkeys = Object.keys(WASI_SYSROOT_HEADERS);
    for (var hi = 0; hi < hkeys.length; hi++) {
      fs.writeText('/' + hkeys[hi], WASI_SYSROOT_HEADERS[hkeys[hi]]);
    }
    var stdKeys = Object.keys(stdBundle || {});
    for (var si = 0; si < stdKeys.length; si++) {
      fs.writeText('/sc/' + stdKeys[si], stdBundle[stdKeys[si]]);
    }
    var seededCount = 0;
    if (seedCache) {
      var ckeys = Object.keys(seedCache);
      for (var ci = 0; ci < ckeys.length; ci++) {
        var ck = ckeys[ci];
        var cv = seedCache[ck];
        var vpath = ck.indexOf('/tmp/cache/') === 0 ? ck : ('/tmp/cache/' + ck.replace(/^\/+/, ''));
        var bytes = cv instanceof Uint8Array ? cv : (typeof cv === 'string' ? decodeBase64(cv) : null);
        if (bytes && bytes.length > 0) {
          fs.writeBytes(vpath, bytes);
          seededCount += 1;
        }
      }
    }
    var threadedCompiler = moduleHasThreadSpawn(compilerModule) && typeof SharedArrayBuffer !== 'undefined' && typeof Worker !== 'undefined';
    var hwCores = (typeof navigator !== 'undefined' && navigator.hardwareConcurrency) ? navigator.hardwareConcurrency : 4;
    var compilerJobs = threadedCompiler ? Math.max(1, Math.min(hwCores, 8)) : 1;
    var jobsFlag = '--jobs=' + compilerJobs;
    var baseEnv = [
      'SC_STD_DIR=/sc/std',
      'WASI_SYSROOT=/sysroot',
      'SC_CACHE_DIR=/tmp/cache',
      'TMPDIR=/tmp',
      'HOME=/work'
    ];
    if (threadedCompiler) baseEnv.push('SC_NCPU=' + compilerJobs);
    var lsp = createLspClient(compilerModule, fs, baseEnv);
    var lastWarmKey = null;
    var lastWarmWasm = null;

    function hashCodeText(str) {
      var h = 2166136261;
      for (var i = 0; i < str.length; i++) {
        h ^= str.charCodeAt(i);
        h = Math.imul(h, 16777619) >>> 0;
      }
      return h.toString(16);
    }

    function sanitizeUserFlags(rawFlags, mode) {
      var list = Array.isArray(rawFlags) ? rawFlags : [];
      var out = [];
      for (var i = 0; i < list.length; i++) {
        var f = String(list[i] || '').trim();
        if (!f || f.charAt(0) !== '-') continue;
        if (f === '-o' || f === '--json' || f === '--emit-c' || f === '--out-dir' || f.indexOf('--out-dir=') === 0) continue;
        if (f === '--jobs' || f.indexOf('--jobs=') === 0) continue;
        if (f === '--target' || f.indexOf('--target=') === 0) continue;
        if (f === '--arch' || f.indexOf('--arch=') === 0) continue;
        if (mode === 'run' || mode === 'emit-c') {
          if (f === '--std' || f === '--lir' || f === '--opt-lir' || f === '--asm' || f.indexOf('--fn=') === 0) continue;
          if (f.indexOf('-march=') === 0 || f.indexOf('--target-cpu=') === 0) continue;
        } else if (mode === 'hotspot') {
          if (f === '--lir' || f === '--opt-lir' || f === '--asm' || f.indexOf('--fn=') === 0) continue;
        }
        out.push(f);
      }
      return out;
    }

    function cachedWasmPath(code, flagKey) {
      return '/tmp/cache/.play_wasm/' + hashCodeText((flagKey || '') + '\0' + (code || '')) + '.wasm';
    }

    function buildWasm(code, extraFlags) {
      var flags = sanitizeUserFlags(extraFlags, 'run');
      var flagKey = flags.join(' ');
      var cacheKey = flagKey + '\0' + (code || '');
      var cpath = cachedWasmPath(code, flagKey);
      var prevBytes = fs.readBytes(cpath);
      if (prevBytes && prevBytes.length > 8) {
        lastWarmKey = cacheKey;
        lastWarmWasm = new Uint8Array(prevBytes);
        return { rb: { exitCode: 0, stdout: '', stderr: '' }, compileMs: 0, outBytes: lastWarmWasm, cached: true };
      }
      fs.mkdirp('/tmp/cache/.play_build');
      fs.nodes.delete('/work/out.wasm');
      fs.writeText('/work/main.spc', code);
      var argv = ['super-c', 'build', '--target=wasm', jobsFlag, '--out-dir=/tmp/cache/.play_build'].concat(flags, ['/work/main.spc', '-o', '/work/out.wasm']);
      var t0 = Date.now();
      var rb = runWasmSync(compilerModule, fs, argv, baseEnv);
      var cMs = Date.now() - t0;
      var outBytes = rb.exitCode === 0 ? fs.readBytes('/work/out.wasm') : null;
      if (rb.exitCode === 0 && outBytes) {
        lastWarmKey = cacheKey;
        lastWarmWasm = new Uint8Array(outBytes);
        fs.mkdirp('/tmp/cache/.play_wasm');
        fs.writeBytes(cpath, lastWarmWasm);
      }
      return { rb: rb, compileMs: cMs, outBytes: outBytes, cached: false };
    }

    function warmup(code, extraFlags) {
      var b = buildWasm(code || '', extraFlags || ['-O2']);
      return { ok: b.rb.exitCode === 0 && !!b.outBytes, compileMs: b.compileMs, cached: !!b.cached };
    }

    function hashBytes(u8) {
      var n = u8 ? u8.length : 0;
      var h = (2166136261 ^ n) >>> 0;
      var step = n > 4096 ? Math.floor(n / 1024) : 1;
      for (var i = 0; i < n; i += step) {
        h ^= u8[i];
        h = Math.imul(h, 16777619) >>> 0;
      }
      if (n > 0) {
        h ^= u8[n - 1];
        h = Math.imul(h, 16777619) >>> 0;
      }
      return n + ':' + h.toString(16);
    }

    function collectNewCache(seen) {
      var added = [];
      fs.nodes.forEach(function (node, k) {
        if (node.kind === 'file' && k.indexOf('/tmp/cache/') === 0 && !k.endsWith('/.sweep') && !k.endsWith('/.lock') && !k.endsWith('.tmp')) {
          var fp = hashBytes(node.data);
          if (seen && typeof seen.get === 'function') {
            if (seen.get(k) === fp) return;
            seen.set(k, fp);
          } else if (seen && typeof seen.has === 'function') {
            if (seen.has(k)) return;
            seen.add(k);
          }
          added.push([k, new Uint8Array(node.data)]);
        }
      });
      return added;
    }

    function exec(mode, code, opts) {
      var optObj = opts && typeof opts === 'object' ? opts : {};
      var tgt = String(optObj.target || 'linux');
      var arch = String(optObj.arch || 'x86_64');
      var rawFlags = Array.isArray(optObj.flags) ? optObj.flags : ['-O2'];
      if ((mode || 'run') === 'run') {
        var runFlags = sanitizeUserFlags(rawFlags, 'run');
        var runFlagKey = runFlags.join(' ');
        var runCacheKey = runFlagKey + '\0' + (code || '');
        var cachedWasm = (runCacheKey === lastWarmKey && lastWarmWasm) ? lastWarmWasm : fs.readBytes(cachedWasmPath(code, runFlagKey));
        if (cachedWasm && cachedWasm.length > 8) {
          lastWarmKey = runCacheKey;
          lastWarmWasm = new Uint8Array(cachedWasm);
          var tw0 = Date.now();
          var cachedMod = new WebAssembly.Module(lastWarmWasm);
          var cachedFs = new MemFS();
          cachedFs.mkdirp('/work');
          cachedFs.mkdirp('/tmp');
          var rrw = runWasmSync(cachedMod, cachedFs, ['main'], ['HOME=/work', 'TMPDIR=/tmp']);
          return {
            mode: 'run',
            cached: true,
            exitCode: rrw.exitCode,
            stdout: rrw.stdout,
            stderr: rrw.stderr,
            compileMs: 0,
            runMs: Date.now() - tw0
          };
        }
      }
      fs.removeTree('/work/emitc');
      fs.nodes.delete('/work/out.wasm');
      fs.writeText('/work/main.spc', code);
      var t0 = Date.now();
      if (mode === 'fmt') {
        var rf = runWasmSync(compilerModule, fs, ['super-c', 'fmt', '/work/main.spc'], baseEnv);
        return {
          mode: 'fmt',
          exitCode: rf.exitCode,
          stdout: rf.stdout,
          stderr: rf.stderr,
          formatted: fs.readText('/work/main.spc'),
          compileMs: Date.now() - t0
        };
      }
      function stripWorkPrefix(s) {
        return String(s || '').replace(/\/work\//g, '');
      }
      if (mode === 'check') {
        var rc = runWasmSync(compilerModule, fs, ['super-c', 'lint', '--target=wasm', jobsFlag, '/work/main.spc'], baseEnv);
        return {
          mode: 'check',
          exitCode: rc.exitCode,
          stdout: stripWorkPrefix(rc.stdout),
          stderr: stripWorkPrefix(rc.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'lint') {
        var rl = runWasmSync(compilerModule, fs, ['super-c', 'lint', '--const', '--proofs', '--target=wasm', jobsFlag, '/work/main.spc'], baseEnv);
        return {
          mode: 'lint',
          exitCode: rl.exitCode,
          stdout: stripWorkPrefix(rl.stdout),
          stderr: stripWorkPrefix(rl.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'test') {
        var tCachePath = '/tmp/cache/.play_test/' + hashCodeText(code || '') + '.wasm';
        var tBytes = fs.readBytes(tCachePath);
        var tCached = !!(tBytes && tBytes.length > 8);
        var tCompileMs = 0;
        var tCompErr = '';
        if (!tCached) {
          fs.mkdirp('/tmp/cache/.play_build_test');
          fs.nodes.delete('/work/test.wasm');
          var rt = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'test', '--target=wasm', '--no-run', jobsFlag, '--out-dir=/tmp/cache/.play_build_test', '-O2', '-o', '/work/test.wasm', '/work/main.spc'],
            baseEnv
          );
          tCompileMs = Date.now() - t0;
          if (rt.exitCode !== 0) {
            return {
              mode: 'test',
              exitCode: rt.exitCode,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr),
              compileMs: tCompileMs
            };
          }
          tBytes = fs.readBytes('/work/test.wasm');
          if (!tBytes || tBytes.length <= 8) {
            return {
              mode: 'test',
              exitCode: 1,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr) + '\nplayground: compiler did not emit /work/test.wasm',
              compileMs: tCompileMs
            };
          }
          tCompErr = stripWorkPrefix(rt.stderr);
          fs.mkdirp('/tmp/cache/.play_test');
          fs.writeBytes(tCachePath, new Uint8Array(tBytes));
        }
        var tt1 = Date.now();
        var testMod = new WebAssembly.Module(tBytes);
        var testFs = new MemFS();
        testFs.mkdirp('/work');
        testFs.mkdirp('/tmp');
        var trr = runWasmSync(testMod, testFs, ['__tests'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'test',
          cached: tCached,
          exitCode: trr.exitCode,
          stdout: trr.stdout,
          stderr: (tCompErr ? tCompErr + '\n' : '') + trr.stderr,
          compileMs: tCompileMs,
          runMs: Date.now() - tt1
        };
      }
      if (mode === 'bench') {
        var bCachePath = '/tmp/cache/.play_bench/' + hashCodeText(code || '') + '.wasm';
        var bBytes = fs.readBytes(bCachePath);
        var bCached = !!(bBytes && bBytes.length > 8);
        var bCompileMs = 0;
        var bCompErr = '';
        if (!bCached) {
          fs.mkdirp('/tmp/cache/.play_build_bench');
          fs.nodes.delete('/work/bench.wasm');
          var rbn = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'bench', '--target=wasm', '--no-run', '--profile=release', jobsFlag, '--out-dir=/tmp/cache/.play_build_bench', '-o', '/work/bench.wasm', '/work/main.spc'],
            baseEnv
          );
          bCompileMs = Date.now() - t0;
          if (rbn.exitCode !== 0) {
            return {
              mode: 'bench',
              exitCode: rbn.exitCode,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr),
              compileMs: bCompileMs
            };
          }
          bBytes = fs.readBytes('/work/bench.wasm');
          if (!bBytes || bBytes.length <= 8) {
            return {
              mode: 'bench',
              exitCode: 1,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr) + '\nplayground: compiler did not emit /work/bench.wasm',
              compileMs: bCompileMs
            };
          }
          bCompErr = stripWorkPrefix(rbn.stderr);
          fs.mkdirp('/tmp/cache/.play_bench');
          fs.writeBytes(bCachePath, new Uint8Array(bBytes));
        }
        var bt1 = Date.now();
        var benchMod = new WebAssembly.Module(bBytes);
        var benchFs = new MemFS();
        benchFs.mkdirp('/work');
        benchFs.mkdirp('/tmp');
        var brr = runWasmSync(benchMod, benchFs, ['bench'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'bench',
          cached: bCached,
          exitCode: brr.exitCode,
          stdout: brr.stdout,
          stderr: (bCompErr ? bCompErr + '\n' : '') + brr.stderr,
          compileMs: bCompileMs,
          runMs: Date.now() - bt1
        };
      }
      if (mode === 'hotspot') {
        var rh = runWasmSync(compilerModule, fs, ['super-c', 'hotspot', '--static', '--target=wasm', jobsFlag, '/work/main.spc'], baseEnv);
        return {
          mode: 'hotspot',
          exitCode: rh.exitCode,
          stdout: stripWorkPrefix(rh.stdout),
          stderr: stripWorkPrefix(rh.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'inspect') {
        var insFlags = sanitizeUserFlags(rawFlags, 'inspect');
        var insCacheKey = tgt + '\0' + arch + '\0' + insFlags.join(' ') + '\0' + (code || '');
        var insCachePath = '/tmp/cache/.play_inspect/' + hashCodeText(insCacheKey) + '.json';
        var prevIns = fs.readText(insCachePath);
        if (prevIns) {
          try {
            var cachedIns = JSON.parse(prevIns);
            if (cachedIns) {
              return {
                mode: 'inspect',
                cached: true,
                exitCode: 0,
                inspect: cachedIns,
                inspectFlags: insFlags,
                stdout: '',
                stderr: '',
                compileMs: 0
              };
            }
          } catch (_) {}
        }
        var insArgv = ['super-c', 'inspect', '--json', jobsFlag, '--target=' + tgt, '--arch=' + arch].concat(insFlags, ['/work/main.spc']);
        var ri = runWasmSync(compilerModule, fs, insArgv, baseEnv);
        var parsedIns = null;
        if (ri.exitCode === 0 && ri.stdout) {
          try {
            parsedIns = JSON.parse(ri.stdout);
          } catch (_) {
            parsedIns = null;
          }
        }
        if (parsedIns) {
          fs.mkdirp('/tmp/cache/.play_inspect');
          fs.writeText(insCachePath, ri.stdout);
        }
        return {
          mode: 'inspect',
          cached: false,
          exitCode: parsedIns ? 0 : (ri.exitCode || 1),
          inspect: parsedIns,
          inspectFlags: insFlags,
          stdout: stripWorkPrefix(ri.stdout),
          stderr: stripWorkPrefix(ri.stderr),
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'emit-c') {
        var ecFlags = sanitizeUserFlags(rawFlags, 'emit-c');
        var ecArgv = ['super-c', 'build', '--target=wasm', '--emit-c', jobsFlag, '--out-dir=/work/emitc'].concat(ecFlags, ['/work/main.spc']);
        var re = runWasmSync(compilerModule, fs, ecArgv, baseEnv);
        var compileMs = Date.now() - t0;
        var emittedCFiles = [];
        if (re.exitCode === 0) {
          var files = [];
          fs.nodes.forEach(function (node, k) {
            if (node.kind !== 'file' || k.indexOf('/work/emitc/') !== 0) return;
            var base = k.slice(k.lastIndexOf('/') + 1);
            if (k.endsWith('.c') || k.endsWith('.h') || base === '__cflags' || base === '__ldflags' || base === '__units') {
              files.push(k);
            }
          });
          files.sort();
          var stripPrefix = '/work/emitc/debug/raw/';
          var hasRawPrefix = files.length > 0 && files.every(function (k) { return k.indexOf(stripPrefix) === 0; });
          if (!hasRawPrefix) stripPrefix = '/work/emitc/';
          for (var i = 0; i < files.length; i++) {
            emittedCFiles.push({ path: files[i].slice(stripPrefix.length), text: fs.readText(files[i]) });
          }
        }
        return {
          mode: 'emit-c',
          exitCode: re.exitCode,
          stdout: stripWorkPrefix(re.stdout),
          stderr: stripWorkPrefix(re.stderr),
          emittedCFiles: emittedCFiles,
          compileMs: compileMs
        };
      }
      // Default: compile to wasm and execute.
      var b = buildWasm(code, rawFlags);
      if (b.rb.exitCode !== 0) {
        return {
          mode: 'run',
          exitCode: b.rb.exitCode,
          stdout: stripWorkPrefix(b.rb.stdout),
          stderr: stripWorkPrefix(b.rb.stderr),
          compileMs: b.compileMs
        };
      }
      if (!b.outBytes) {
        return {
          mode: 'run',
          exitCode: 1,
          stdout: stripWorkPrefix(b.rb.stdout),
          stderr: stripWorkPrefix(b.rb.stderr) + '\nplayground: compiler did not emit /work/out.wasm',
          compileMs: b.compileMs
        };
      }
      var t1 = Date.now();
      var userMod = new WebAssembly.Module(b.outBytes);
      userMod.__scMemSpec = parseMemoryImport(b.outBytes);
      var userFs = new MemFS();
      userFs.mkdirp('/work');
      userFs.mkdirp('/tmp');
      var rr = runWasmSync(userMod, userFs, ['main'], ['HOME=/work', 'TMPDIR=/tmp', 'SC_NCPU=' + compilerJobs]);
      var compErr = stripWorkPrefix(b.rb.stderr);
      return {
        mode: 'run',
        exitCode: rr.exitCode,
        stdout: rr.stdout,
        stderr: (compErr ? compErr + '\n' : '') + rr.stderr,
        compileMs: b.compileMs,
        runMs: Date.now() - t1
      };
    }

    return {
      fs: fs,
      exec: exec,
      warmup: warmup,
      collectNewCache: collectNewCache,
      lsp: lsp,
      stdFiles: stdKeys.length,
      seededCacheFiles: seededCount
    };
  }

  // Browser Web Worker / SharedWorker entrypoint.
  var isShared = typeof SharedWorkerGlobalScope !== 'undefined' && typeof self !== 'undefined' && (self instanceof SharedWorkerGlobalScope);
  var isDedicated = !isShared && typeof self !== 'undefined' && typeof self.postMessage === 'function' && typeof module === 'undefined';
  if (isShared || isDedicated) {
    var session = null;
    var cacheDb = null;
    var cacheNs = '';
    var persistedKeys = new Map();
    var initPromise = null;
    var prewarmDone = false;
    var DEFAULT_HELLO = [
      '// Super-C running natively inside your browser via WebAssembly.',
      'pub fn main() i32 {',
      '    let name = "Super-C";',
      '    println("Hello from {} in WebAssembly!", name);',
      '    let mut sum: i64 = 0;',
      '    for i in 1..=10 {',
      '        sum += i;',
      '    }',
      '    println("Sum 1..=10 = {}", sum);',
      '    return 0;',
      '}',
      ''
    ].join('\n');

    var flushTimer = null;
    function flushCacheToIdb() {
      if (!session || !cacheDb || !cacheNs) return;
      var added = session.collectNewCache(persistedKeys);
      if (added.length) idbSaveEntries(cacheDb, cacheNs, added);
    }
    function scheduleFlushCacheToIdb() {
      if (flushTimer !== null) return;
      flushTimer = setTimeout(function () {
        flushTimer = null;
        flushCacheToIdb();
      }, 50);
    }

    function joinBase(baseUrl, rel) {
      if (!baseUrl) return rel;
      return baseUrl.replace(/\/+$/, '') + '/' + rel.replace(/^\/+/, '');
    }

    function ensureLoaded(baseUrl, bundledHint, statusPort) {
      if (session) return Promise.resolve(session);
      if (initPromise) return initPromise;
      var p = fetch(joinBase(baseUrl, 'play/manifest.json'), { cache: 'no-cache' }).then(function (r) {
        if (!r.ok) {
          if (bundledHint) return null;
          throw new Error('missing');
        }
        return r.json();
      }).catch(function (err) {
        if (bundledHint) return null;
        throw err;
      }).then(function (man) {
        if (man) {
          if (!man.bundled) throw new Error('not-bundled');
          return loadFromUrls(
            joinBase(baseUrl, man.wasm || 'play/super-c.wasm'),
            joinBase(baseUrl, man.std || 'play/std-bundle.json'),
            man.cache ? joinBase(baseUrl, man.cache) : null,
            statusPort
          );
        }
        return loadFromUrls(
          joinBase(baseUrl, 'play/super-c.wasm'),
          joinBase(baseUrl, 'play/std-bundle.json'),
          joinBase(baseUrl, 'play/cache-bundle.json'),
          statusPort
        );
      });
      initPromise = p.catch(function (err) {
        initPromise = null;
        throw err;
      });
      return initPromise;
    }

    function handlePortMessage(port, msg) {
      if (msg.type === 'prewarm') {
        if (prewarmDone) {
          port.postMessage({ type: 'prewarmed' });
          return;
        }
        var base = msg.baseUrl || '';
        ensureLoaded(base, true, null).then(function (sess) {
          // Signal readiness immediately so visible snippet lsp-sync requests run without waiting
          // behind full compile/inspect prewarming.
          port.postMessage({ type: 'prewarmed' });
          if (!prewarmDone) {
            prewarmDone = true;
            var src = msg.code || DEFAULT_HELLO;
            setTimeout(function () {
              if (!session) return;
              try {
                session.warmup(src, ['-O2']);
                scheduleFlushCacheToIdb();
              } catch (_) {}
            }, 120);
          }
        }).catch(function () {
          port.postMessage({ type: 'prewarmed' });
        });
        return;
      }
      if (msg.type === 'init') {
        ensureLoaded(msg.baseUrl || '', !!msg.bundled, port).then(function (sess) {
          port.postMessage({ type: 'ready', stdFiles: sess.stdFiles, cacheFiles: sess.seededCacheFiles });
        }).catch(function (err) {
          var em = err && err.message ? String(err.message) : String(err || '');
          if (em === 'not-bundled' || em === 'missing') {
            port.postMessage({ type: 'not-bundled' });
          } else {
            port.postMessage({ type: 'error', error: 'Failed to load playground Wasm: ' + em });
          }
        });
        return;
      }
      if (msg.type === 'load-local') {
        try {
          var mod = new WebAssembly.Module(msg.wasmBytes);
          session = createSession(mod, msg.stdBundle || {}, null);
          port.postMessage({ type: 'ready', stdFiles: session.stdFiles });
        } catch (err) {
          port.postMessage({ type: 'error', id: msg.id, error: String(err) });
        }
        return;
      }
      if (msg.type === 'warmup') {
        if (!session) return;
        try {
          var wr = session.warmup(msg.code || '', ['-O2']);
          port.postMessage({ type: 'warmed', ok: wr.ok, compileMs: wr.compileMs, cached: wr.cached });
          scheduleFlushCacheToIdb();
          var wOpts = msg.opts && typeof msg.opts === 'object' ? msg.opts : null;
          var wCode = msg.code || '';
          var wInsFlags = wOpts && Array.isArray(wOpts.flags) ? wOpts.flags : ['--profile=release'];
          if (wOpts && wOpts.target && wOpts.arch) {
            setTimeout(function () {
              if (!session) return;
              try {
                session.exec('inspect', wCode, { target: wOpts.target, arch: wOpts.arch, flags: wInsFlags });
                scheduleFlushCacheToIdb();
              } catch (_) {}
            }, 0);
          }
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-sync') {
        if (!session) return;
        try {
          var sr = session.lsp.sync(msg.code || '', msg.version || 1, !!msg.wantTokens, !!msg.wantHints);
          sr.type = 'lsp-sync';
          sr.id = msg.id;
          sr.version = msg.version;
          port.postMessage(sr);
          scheduleFlushCacheToIdb();
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-hover') {
        if (!session) return;
        try {
          var hr = session.lsp.hover(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          hr.type = 'lsp-hover';
          hr.id = msg.id;
          port.postMessage(hr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-complete') {
        if (!session) return;
        try {
          var cr = session.lsp.complete(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          cr.type = 'lsp-complete';
          cr.id = msg.id;
          port.postMessage(cr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-sig') {
        if (!session) return;
        try {
          var gr = session.lsp.signatureHelp(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          gr.type = 'lsp-sig';
          gr.id = msg.id;
          port.postMessage(gr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-def') {
        if (!session) return;
        try {
          var dr = session.lsp.definition(msg.code || '', msg.version || 1, msg.line || 0, msg.character || 0);
          dr.type = 'lsp-def';
          dr.id = msg.id;
          port.postMessage(dr);
        } catch (_) {}
        return;
      }
      if (msg.type === 'lsp-fmt') {
        if (!session) return;
        try {
          var fr = session.lsp.format(msg.code || '', msg.version || 1);
          fr.type = 'lsp-fmt';
          fr.id = msg.id;
          port.postMessage(fr);
        } catch (_) {
          port.postMessage({ type: 'lsp-fmt', id: msg.id, edits: null, ms: 0 });
        }
        return;
      }
      if (msg.type === 'exec') {
        if (!session) {
          port.postMessage({ type: 'error', error: 'Compiler is not loaded.' });
          return;
        }
        try {
          var res = session.exec(msg.mode || 'run', msg.code || '', msg.opts || {});
          res.type = 'result';
          res.id = msg.id;
          if (msg.inspectKey) res.inspectKey = msg.inspectKey;
          if (msg.hotspotKey) res.hotspotKey = msg.hotspotKey;
          port.postMessage(res);
          scheduleFlushCacheToIdb();
        } catch (err) {
          port.postMessage({ type: 'error', id: msg.id, error: String(err) });
        }
      }
    }

    if (isShared) {
      self.onconnect = function (ev) {
        var port = ev.ports[0];
        port.onmessage = function (e) { handlePortMessage(port, e.data || {}); };
        port.start();
      };
    } else {
      self.onmessage = function (e) { handlePortMessage(self, e.data || {}); };
    }

    function loadFromUrls(wasmUrl, stdUrl, cacheUrl, statusPort) {
      if (statusPort) statusPort.postMessage({ type: 'status', text: 'Downloading super-c.wasm & std...' });
      return Promise.all([
        fetch(wasmUrl).then(function (r) {
          if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + wasmUrl);
          return r.arrayBuffer();
        }),
        fetch(stdUrl).then(function (r) {
          if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + stdUrl);
          return r.json();
        }),
        openCacheDb()
      ]).then(function (triple) {
        var wasmBuf = triple[0];
        var stdObj = triple[1];
        cacheDb = triple[2];
        cacheNs = computeCacheNamespace(wasmBuf, stdObj);
        if (statusPort) statusPort.postMessage({ type: 'status', text: 'Compiling WebAssembly module...' });
        return Promise.all([
          WebAssembly.compile(wasmBuf),
          idbLoadNamespace(cacheDb, cacheNs)
        ]).then(function (resPair) {
          var mod = resPair[0];
          mod.__scMemSpec = parseMemoryImport(new Uint8Array(wasmBuf));
          var idbCache = resPair[1] || {};
          var markerKey = '__sc_bundle_url__';
          var seededUrl = '';
          if (idbCache[markerKey]) {
            try { seededUrl = DECODER.decode(idbCache[markerKey]); } catch (_) { seededUrl = ''; }
            delete idbCache[markerKey];
          }
          var needBundle = !!(cacheUrl && seededUrl !== cacheUrl);
          var bundlePromise = needBundle
            ? fetch(cacheUrl).then(function (r) { return r.ok ? r.json() : null; }).catch(function () { return null; })
            : Promise.resolve(null);
          return bundlePromise.then(function (bundledCache) {
            var merged = {};
            persistedKeys = new Map();
            var toPersist = [];
            function recordSig(key, bytes) {
              var inLen = bytes ? bytes.length : 0;
              var ih = (2166136261 ^ inLen) >>> 0;
              var istep = inLen > 4096 ? Math.floor(inLen / 1024) : 1;
              for (var iq = 0; iq < inLen; iq += istep) {
                ih ^= bytes[iq];
                ih = Math.imul(ih, 16777619) >>> 0;
              }
              if (inLen > 0) {
                ih ^= bytes[inLen - 1];
                ih = Math.imul(ih, 16777619) >>> 0;
              }
              persistedKeys.set(key, inLen + ':' + ih.toString(16));
            }
            if (bundledCache) {
              var bkeys = Object.keys(bundledCache);
              for (var bi = 0; bi < bkeys.length; bi++) {
                var bk = bkeys[bi];
                var bv = bundledCache[bk];
                var bbytes = bv instanceof Uint8Array ? bv : (typeof bv === 'string' ? decodeBase64(bv) : null);
                if (bbytes && bbytes.length > 0) {
                  var bp = bk.indexOf('/tmp/cache/') === 0 ? bk : ('/tmp/cache/' + bk.replace(/^\/+/, ''));
                  merged[bp] = bbytes;
                  if (!idbCache[bp]) {
                    toPersist.push([bp, bbytes]);
                    recordSig(bp, bbytes);
                  }
                }
              }
              if (cacheDb && cacheUrl) {
                toPersist.push([markerKey, ENCODER.encode(cacheUrl)]);
              }
            }
            var ikeys = Object.keys(idbCache);
            for (var ii = 0; ii < ikeys.length; ii++) {
              merged[ikeys[ii]] = idbCache[ikeys[ii]];
              recordSig(ikeys[ii], idbCache[ikeys[ii]]);
            }
            session = createSession(mod, stdObj, merged);
            if (toPersist.length && cacheDb && cacheNs) {
              idbSaveEntries(cacheDb, cacheNs, toPersist);
            }
            return session;
          });
        });
      });
    }
  }

  // Node.js CommonJS export for automated end-to-end verification.
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = {
      MemFS: MemFS,
      decodeBase64: decodeBase64,
      runWasmSync: runWasmSync,
      createLspClient: createLspClient,
      createSession: createSession,
      WASI_SYSROOT_HEADERS: WASI_SYSROOT_HEADERS
    };
  }
})();
)";
}
