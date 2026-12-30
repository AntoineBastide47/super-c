// Playground HTML shell, WASM staging, and example bundling.
import doc::playground::assets_worker as *;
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
