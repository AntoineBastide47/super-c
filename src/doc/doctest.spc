// Executable doc-test runner for fenced Super-C blocks in `.spc` doc comments and `.md` files.
// Uses `doc::extract` for fence and `# ` hidden-line parsing, wraps bare snippets in `fn main() i32`,
// and compiles and runs each case in an isolated temporary directory.
import atomic;
import doc::extract as dex;
import driver::util as dutil;
import lexer::lexer as lex;
import lexer::token as tok;
import lexer::token_type as ltt;
import module::loader as loader;
import std::platform::env as penv;
import std::platform::fs;
import std::platform::process;

static mut DT_SEQ: u64 = 0;

/// Extracted Super-C code block from a doc comment or Markdown guide queued for compile/run verification.
pub(package) struct DoctestCase {
    pub(package) file: String,
    pub(package) line: u32,
    pub(package) kind: u8,
    pub(package) code: String,
}

/// Aggregate pass, fail, and ignore tallies returned after executing a batch of `DoctestCase`s.
pub(package) struct DoctestSummary {
    pub(package) passed: u32,
    pub(package) failed: u32,
    pub(package) ignored: u32,
}

const fn is_markdown_file(path: str) bool {
    return path.ends_with(".md") || path.ends_with(".markdown");
}

const fn advance_line(src: str, from: usize, to: usize, cur_line: u32) u32 {
    let mut line = cur_line;
    let lim = if to > src.len() {
        src.len()
    } else {
        to
    };
    let mut i = from;
    while i < lim {
        if src[i] == b'\n' {
            line += 1;
        }
        i += 1;
    }
    return line;
}

const fn has_blank_or_code_between(src: str, a: usize, b: usize) bool {
    let lim = if b > src.len() {
        src.len()
    } else {
        b
    };
    let mut nl: u32 = 0;
    let mut i = a;
    while i < lim {
        let c = src[i];
        if c == b'\n' {
            nl += 1;
            if nl >= 2 {
                return true;
            }
        } else if c != b' ' && c != b'\t' && c != b'\r' {
            return true;
        }
        i += 1;
    }
    return false;
}

fn push_fences(out: &mut Vector<DoctestCase>, file: str, fences: &mut Vector<dex::DocFence>, base_line: u32) {
    for i in 0..fences.len() {
        let f = fences.index_mut(i);
        if f.kind == dex::FENCE_OTHER {
            continue;
        }
        let line = if base_line > 0 && f.line > 0 {
            base_line + f.line - 1
        } else {
            f.line
        };
        out.push(
            DoctestCase {
                file: String::from_str(file),
                line: line,
                kind: f.kind,
                code: replace(&mut f.code, String::new()),
            },
        );
    }
}

fn flush_doc_block(out: &mut Vector<DoctestCase>, file: str, block_text: &mut String, block_line: u32, block_off: u32) {
    if block_text.len() == 0 {
        return;
    }
    let (_, _, _, mut fences) = dex::parse_doc_markdown(block_text.as_str(), block_off);
    push_fences(out, file, &mut fences, block_line);
    block_text.clear();
}

pub(package) fn extract_doctests(file: str, src: str) Vector<DoctestCase> {
    let mut out = Vector::<DoctestCase>::new();
    if is_markdown_file(file) {
        let mut fences = dex::extract_markdown_fences(src);
        push_fences(&mut out, file, &mut fences, 1);
        return out;
    }

    let mut hdr = dex::extract_module_header(src);
    let hdr_end = if hdr.kind != dex::DOC_NONE {
        push_fences(&mut out, file, &mut hdr.fences, 1);
        hdr.end
    } else {
        0u32
    };

    let mut buf = String::from_str(src);
    let mut toks = Vector::<tok::Token>::new();
    {
        let mut lx = lex::Lexer::new(&mut buf, file);
        lx.keep_trivia = true;
        lx.scan_tokens();
        toks = lx.take_tokens();
    }

    let mut cur_off: usize = 0;
    let mut cur_line: u32 = 1;
    let mut block_text = String::new();
    let mut block_line: u32 = 1;
    let mut block_off: u32 = 0;
    let mut prev_doc_end: usize = 0;

    for i in 0..toks.len() {
        let t = *toks.at(i);
        let k = t.kind();
        if k == ltt::TokenType::Eof {
            break;
        }
        let ts = t.start() as usize;
        let te = t.end() as usize;
        cur_line = advance_line(src, cur_off, ts, cur_line);
        cur_off = ts;

        if hdr_end > 0 && t.end() <= hdr_end {
            continue;
        }

        if k == ltt::TokenType::DocLineComment {
            if block_text.len() != 0 && has_blank_or_code_between(src, prev_doc_end, ts) {
                flush_doc_block(&mut out, file, &mut block_text, block_line, block_off);
            }
            if block_text.len() == 0 {
                block_line = cur_line;
                block_off = t.start();
            } else {
                block_text.push_byte(b'\n');
            }
            let raw = src.slice(ts, te);
            let mut body = if raw.len() >= 3 {
                raw.slice(3, raw.len())
            } else {
                ""
            };
            if body.starts_with(" ") {
                body = body.slice(1, body.len());
            }
            block_text.push_str(body);
            prev_doc_end = te;
        } else {
            flush_doc_block(&mut out, file, &mut block_text, block_line, block_off);
        }
    }
    flush_doc_block(&mut out, file, &mut block_text, block_line, block_off);
    return out;
}

fn has_fn_main(code: str) bool {
    let mut buf = String::from_str(code);
    let mut lx = lex::Lexer::new(&mut buf, "<doctest>");
    lx.scan_tokens();
    let toks = lx.take_tokens();
    let mut i: usize = 0;
    while i + 2 < toks.len() {
        let t0 = *toks.at(i);
        if t0.kind() == ltt::TokenType::Fn {
            let t1 = *toks.at(i + 1);
            let t2 = *toks.at(i + 2);
            if t1.kind() == ltt::TokenType::Identifier && t2.kind() == ltt::TokenType::LeftParen {
                let nm = code.slice(t1.start() as usize, t1.end() as usize);
                if nm == "main" {
                    return true;
                }
            }
        }
        i += 1;
    }
    return false;
}

fn has_top_decl(code: str) bool {
    let mut buf = String::from_str(code);
    let mut lx = lex::Lexer::new(&mut buf, "<doctest>");
    lx.scan_tokens();
    let toks = lx.take_tokens();
    let mut i: usize = 0;
    while i < toks.len() {
        let k = toks.at(i).kind();
        if k == ltt::TokenType::Import {
            while i < toks.len() && toks.at(i).kind() != ltt::TokenType::Semicolon {
                i += 1;
            }
            if i < toks.len() {
                i += 1;
            }
            continue;
        }
        if k == ltt::TokenType::At || k == ltt::TokenType::Pub || k == ltt::TokenType::Struct || k == ltt::TokenType::Enum || k == ltt::TokenType::Union || k == ltt::TokenType::Interface || k == ltt::TokenType::Extend || k == ltt::TokenType::Type || k == ltt::TokenType::Extern || k == ltt::TokenType::Static {
            return true;
        }
        if k == ltt::TokenType::Fn {
            return i + 1 < toks.len() && toks.at(i + 1).kind() != ltt::TokenType::LeftParen;
        }
        if k == ltt::TokenType::Const {
            return i + 1 < toks.len() && toks.at(i + 1).kind() == ltt::TokenType::Fn;
        }
        if k == ltt::TokenType::Unsafe {
            if i + 1 < toks.len() {
                let nk = toks.at(i + 1).kind();
                return nk == ltt::TokenType::Fn || nk == ltt::TokenType::Extern || nk == ltt::TokenType::Interface || nk == ltt::TokenType::Extend;
            }
            return false;
        }
        if k == ltt::TokenType::Identifier {
            let t0 = *toks.at(i);
            let txt = code.slice(t0.start() as usize, t0.end() as usize);
            if txt == "spec" || txt == "lemma" || txt == "sealed" {
                return true;
            }
            if txt == "ghost" {
                return i + 1 < toks.len() && toks.at(i + 1).kind() == ltt::TokenType::Fn;
            }
        }
        return false;
    }
    return false;
}

fn append_auto_import(out: &mut String, code: str, auto_import_mod: str) {
    let m = auto_import_mod.trim();
    if m.len() == 0 {
        return;
    }
    let stmt = if m.starts_with("import ") {
        if m.ends_with(";") {
            String::from_str(m)
        } else {
            format("{};", m)
        }
    } else {
        format("import {};", m)
    };
    let imp_space = format("import {} ", m);
    if code.contains(&stmt) || code.contains(&imp_space) {
        return;
    }
    out.push_string(&stmt);
    out.push_byte(b'\n');
}

fn ends_with_top_return(body: str) bool {
    let mut depth: i32 = 0;
    let mut last_line = "";
    let mut last_depth: i32 = 0;
    for line in body.lines() {
        let t = line.trim();
        if t.len() == 0 || t.starts_with("//") {
            continue;
        }
        last_line = t;
        last_depth = depth;
        for i in 0..t.len() {
            let b = t[i];
            if b == b'{' {
                depth += 1;
            } else if b == b'}' {
                depth -= 1;
            }
        }
    }
    return last_depth == 0 && (last_line == "return 0;" || last_line.starts_with("return "));
}

/// Wrap `code` into a runnable Super-C program.
/// Snippets defining `fn main` stay unwrapped (with optional `auto_import_mod` prepended);
/// otherwise leading `import ...;` lines are hoisted above a generated `fn main() i32`.
pub(package) fn wrap_doctest_source(code: str, auto_import_mod: str) String {
    let mut out = String::new();
    append_auto_import(&mut out, code, auto_import_mod);

    if has_fn_main(code) {
        out.push_str(code);
        if code.len() > 0 && code[code.len() - 1] != b'\n' {
            out.push_byte(b'\n');
        }
        return out;
    }

    if has_top_decl(code) {
        out.push_str(code);
        if code.len() > 0 && code[code.len() - 1] != b'\n' {
            out.push_byte(b'\n');
        }
        out.push_str("\nfn main() i32 {\n    return 0;\n}\n");
        return out;
    }

    let mut imports = String::new();
    let mut body = String::new();
    let mut in_leading_imports = true;

    for line in code.lines() {
        let t = line.trim();
        if in_leading_imports {
            if t.len() == 0 {
                continue;
            }
            if t.starts_with("import ") && t.ends_with(";") {
                imports.push_str(t);
                imports.push_byte(b'\n');
                continue;
            }
            in_leading_imports = false;
        }
        body.push_str(line);
        body.push_byte(b'\n');
    }

    out.push_string(&imports);
    out.push_str("fn main() i32 {\n");
    for line in body.lines() {
        if line.trim().len() == 0 {
            out.push_byte(b'\n');
        } else {
            out.push_str("    ");
            out.push_str(line);
            out.push_byte(b'\n');
        }
    }
    if !ends_with_top_return(&body) {
        out.push_str("    return 0;\n");
    }
    out.push_str("}\n");
    return out;
}

fn run_child(program: str, argv: []str, cwd: str, std_dir: str, log_path: str) i32 {
    let mut env_buf = Vector::<String>::new();
    let mut env_views = Vector::<str>::new();
    let use_env = std_dir.len() != 0;
    if use_env {
        if let Ok(vars) = penv::vars() {
            let mut it = vars.iter();
            while let Some((k, v)) = it.next() {
                if k == "SC_STD_DIR" {
                    continue;
                }
                env_buf.push(format("{}={}", k, v));
            }
        }
        env_buf.push(format("SC_STD_DIR={}", std_dir));
        for i in 0..env_buf.len() {
            env_views.push(env_buf.at(i).as_str());
        }
    }

    let mut cmd = process::Command::new(argv);
    if program.len() != 0 {
        cmd.program = Some(program);
    }
    if cwd.len() != 0 {
        cmd.cwd = Some(cwd);
    }
    if use_env {
        cmd.env = Some(env_views[0..env_views.len()]);
    }
    cmd.stdin = process::Redirect::Null;
    cmd.stdout = process::Redirect::Path(log_path);
    cmd.stderr = process::Redirect::Stdout;

    switch process::spawn(cmd) {
        Ok(mut ch) => {
            switch ch.wait() {
                Ok(st) => {
                    return switch st {
                        Code(c) => c,
                        Signal(sig) => if sig > 0 {
                            128 + sig
                        } else {
                            -1
                        },
                    };
                },
                Err(_) => {
                    return -1;
                },
            }
        },
        Err(_) => {
            return -1;
        },
    }
}

fn make_temp_dir() Result<String, String> {
    let base = fs::temp_dir().unwrap_or(String::from_str("/tmp"));
    let pid = process::pid().unwrap_or(1);
    // Safety: atomic fetch-add on process-wide sequence counter produces unique temp dir names.
    let seq = unsafe atomic::add_u64(&mut DT_SEQ, 1, 0);
    let dir = format("{}/sc_doctest_{}_{}", base.as_str(), pid, seq);
    if fs::mkdir_all(&dir).is_err() {
        return Err(format("doctest: cannot create temporary directory '{}'", dir.as_str()));
    }
    return Ok(dir);
}

fn bin_ext() str<'static> {
    if PLATFORM == Platform::Windows {
        return ".exe";
    }
    return "";
}

/// Extract and run all fenced Super-C doc-tests across `files` with `compiler_bin`.
/// Sets `SC_STD_DIR=std_dir` when non-empty; returns `(0, summary)` if all pass, else `(1, summary)`.
pub(package) fn run_doctests(compiler_bin: str, files: &Vector<String>, std_dir: str) (i32, DoctestSummary) {
    let mut summary = DoctestSummary { passed: 0, failed: 0, ignored: 0 };
    let mut cases = Vector::<DoctestCase>::new();

    for i in 0..files.len() {
        let path = files.at(i).as_str();
        let content = loader::read_file(path);
        if content.is_none() {
            eprintln("doctest: cannot read '{}'", path);
            summary.failed += 1;
            continue;
        }
        let src = content.unwrap();
        let mut file_cases = extract_doctests(path, &src);
        for j in 0..file_cases.len() {
            let c = file_cases.index_mut(j);
            cases.push(
                DoctestCase {
                    file: replace(&mut c.file, String::new()),
                    line: c.line,
                    kind: c.kind,
                    code: replace(&mut c.code, String::new()),
                },
            );
        }
    }

    if cases.len() == 0 {
        return if summary.failed == 0 {
            0
        } else {
            1
        }, summary;
    }

    let tmp_res = make_temp_dir();
    if tmp_res.is_err() {
        eprintln("{}", tmp_res.unwrap_err().as_str());
        summary.failed += cases.len() as u32;
        return 1, summary;
    }
    let tmp_dir = tmp_res.unwrap();
    defer {
        let _ = fs::remove_all(&tmp_dir);
    }

    let compiler_abs = fs::realpath(compiler_bin).unwrap_or(String::from_str(compiler_bin));
    let std_abs = if std_dir.len() != 0 {
        fs::realpath(std_dir).unwrap_or(String::from_str(std_dir))
    } else {
        String::new()
    };

    for i in 0..cases.len() {
        let c = cases.at(i);
        if c.kind == dex::FENCE_IGNORE {
            summary.ignored += 1;
            continue;
        }

        let src_path = format("{}/dt_{}.spc", tmp_dir.as_str(), i);
        let bin_path = format("{}/dt_{}{}", tmp_dir.as_str(), i, bin_ext());
        let build_log = format("{}/dt_{}.build.log", tmp_dir.as_str(), i);
        let run_log = format("{}/dt_{}.run.log", tmp_dir.as_str(), i);

        let wrapped = wrap_doctest_source(&c.code, "");
        if !dutil::write_file(&src_path, &wrapped) {
            eprintln("FAIL {}:{} (could not write temporary source)", c.file.as_str(), c.line);
            summary.failed += 1;
            continue;
        }

        let build_argv: [str; 5] = [compiler_abs.as_str(), "build", src_path.as_str(), "-o", bin_path.as_str()];
        let compile_rc = run_child(&compiler_abs, build_argv, &tmp_dir, &std_abs, &build_log);

        if c.kind == dex::FENCE_COMPILE_FAIL {
            let log = loader::read_file(&build_log).unwrap_or(String::new());
            let crashed = compile_rc < 0 || compile_rc >= 128 || log.as_str().contains("panic:") || log.as_str().contains(
                "assertion failed:",
            );
            if crashed {
                summary.failed += 1;
                eprintln("FAIL {}:{} (compiler crashed with exit {})", c.file.as_str(), c.line, compile_rc);
                let t = log.as_str().trim();
                if t.len() != 0 {
                    eprintln("{}", t);
                }
            } else if compile_rc != 0 {
                summary.passed += 1;
            } else {
                summary.failed += 1;
                eprintln("FAIL {}:{} (expected compile failure, but compilation succeeded)", c.file.as_str(), c.line);
            }
            continue;
        }

        if compile_rc != 0 {
            summary.failed += 1;
            eprintln("FAIL {}:{} (compile failed with exit {})", c.file.as_str(), c.line, compile_rc);
            if let Some(log) = loader::read_file(&build_log) {
                let t = log.as_str().trim();
                if t.len() != 0 {
                    eprintln("{}", t);
                }
            }
            continue;
        }

        if c.kind == dex::FENCE_NO_RUN {
            summary.passed += 1;
            continue;
        }

        let run_argv: [str; 1] = [bin_path.as_str()];
        let run_rc = run_child(&bin_path, run_argv, &tmp_dir, &std_abs, &run_log);
        if run_rc == 0 {
            summary.passed += 1;
        } else {
            summary.failed += 1;
            eprintln("FAIL {}:{} (runtime exit {})", c.file.as_str(), c.line, run_rc);
            if let Some(log) = loader::read_file(&run_log) {
                let t = log.as_str().trim();
                if t.len() != 0 {
                    eprintln("{}", t);
                }
            }
        }
    }

    let exit_code = if summary.failed == 0 {
        0
    } else {
        1
    };
    return exit_code, summary;
}
