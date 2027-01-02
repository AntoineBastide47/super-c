// Compiler CLI entrypoint and subcommand dispatch.
import driver::util as *;
import cli::opts as *;
import cli::lint_fmt as *;
import cli::commands as *;
import stdio;
import stdlib;
import ast::ast as *;
import driver_shim as shim;
import std::cpu as scpu;
import std::platform::path;
import std::platform::process;
import std::parallel::runtime as prt;
import module::loader as loader;
import target::table as tgt;
import utils::errors as diag;
import driver::extc as *;
import driver::test as *;
import driver::emit as *;
import driver::hotspot as hotspot;
import build_system::manifest as bman;
import build_system::build as bsys;
import build_system::update as bupd;
import lsp::server as lsp_srv;
import lsp::install as lsp_inst;
import lsp::install_tui as lsp_tui;
import bindgen::bindgen as bindgen;
import api::protocol as pr;
import api::server as tsrv;
import driver::script as script;
import ir::cpu_features as cf;

const fn parse_test_shard(s: str, topts: &mut TestOpts) bool {
    let slash = s.find("/");
    if slash < 0 {
        return false;
    }
    let shard = s.slice(0, slash as usize).parse_u64().unwrap_or(0);
    let shards = s.slice(slash as usize + 1, s.len()).parse_u64().unwrap_or(0);
    if shard < 1 || shard > shards || shards > 2147483647 {
        return false;
    }
    topts.shard = shard as i32;
    topts.shards = shards as i32;
    return true;
}

const fn parse_test_flag(arg: str, topts: &mut TestOpts, bad: &mut bool) bool {
    if arg.starts_with("--test-jobs=") {
        topts.jobs = arg.slice(12, arg.len()).parse_i32().unwrap_or(0);
        if topts.jobs < 1 {
            *bad = true;
        }
    } else if arg.starts_with("--test-timeout=") {
        switch arg.slice(15, arg.len()).parse_i32() {
            Some(v) if v >= 0 => {
                topts.timeout = v;
            },
            _ => {
                *bad = true;
            },
        }
    } else if arg == "--test-record-durations" {
        topts.record = true;
    } else if arg.starts_with("--test-record-durations=") && arg.len() > 24 {
        topts.record = true;
        topts.record_to = ((&arg[24]) as *const u8) as *const char;
    } else if arg.starts_with("--test-durations=") && arg.len() > 17 {
        topts.durations = ((&arg[17]) as *const u8) as *const char;
    } else if arg == "--test-no-fork" {
        topts.no_fork = true;
    } else if arg == "--quiet" {
        topts.quiet = true;
    } else if arg == "--no-run" {
        topts.no_run = true;
    } else if arg == "--no-build" {
        topts.no_build = true;
    } else if arg.starts_with("--filter=") {
        topts.filter = (unsafe (arg.ptr() + 9)) as *const char;
    } else if arg.starts_with("--test-filter-file=") && arg.len() > 19 {
        topts.filter_file = ((&arg[19]) as *const u8) as *const char;
    } else if arg.starts_with("--test-shard=") {
        if !parse_test_shard(arg.slice(13, arg.len()), topts) {
            *bad = true;
        }
    } else {
        return false;
    }
    return true;
}

fn exe_std_dir(argv0: *const char) String {
    let ov = stdlib::get_env("SC_STD_DIR").unwrap_or(String::new());
    if ov.len() != 0 {
        return ov;
    }
    let exe = exe_path();
    let path = if exe.len() != 0 {
        exe.as_str()
    } else {
        unsafe str::from_cstr(argv0)
    };
    let mut slash = path.len();
    while slash > 0 && path.byte_at(slash - 1) != b'/' && path.byte_at(slash - 1) != b'\\' {
        slash -= 1;
    }
    let mut base = String::new();
    if slash != 0 {
        base.push_str(path.slice(0, slash - 1));
    } else {
        base.push_str(".");
    }
    let mut cut = base.len();
    for _ in 0..3 {
        let mut probe = String::with_capacity(cut + 4);
        probe.push_str(unsafe str::from_raw(base.as_str().ptr(), cut));
        probe.push_str("/std");
        if is_dir(&probe) {
            return probe;
        }
        let mut k = cut;
        while k > 0 && base.as_str().byte_at(k - 1) != b'/' {
            k = k - 1;
        }
        if k <= 1 {
            break;
        }
        cut = k - 1;
    }
    base.push_str("/std");
    return base;
}

// Declaration order MUST match `bman::subcommand_index` shifted by +1 for `MODE_DEFAULT`.
enum Mode {
    MODE_DEFAULT,
    MODE_BUILD,
    MODE_RELEASE,
    MODE_FMT,
    MODE_LINT,
    MODE_COMMAND,
    MODE_RUN,
    MODE_CLEAN,
    MODE_TEST,
    MODE_BENCH,
    MODE_LSP,
    MODE_NEW,
    MODE_INIT,
    MODE_VENDOR,
    MODE_BINDGEN,
    MODE_TOOL_SERVER,
    MODE_UPDATE,
    MODE_AUDIT,
    MODE_API,
    MODE_HOTSPOT,
    MODE_LIR,
    MODE_DOC,
    MODE_INSPECT,
}

const fn subcommand(arg: str) Mode {
    return (bman::subcommand_index(arg) + 1) as Mode;
}

/// Hook invoked by project tool-compilers (`[tools]` in `build.toml`) after whole-project lint.
/// Receives `std_dir` and returns 0 when all custom analyzers report no findings.
pub(package) type LintTools = fn(str) i32;

fn main(argv: Vector<str>) i32 {
    let mut notify = false;
    if argv.len() >= 2 {
        let m = subcommand(argv[1]);
        notify = m != Mode::MODE_DEFAULT && m != Mode::MODE_LSP && m != Mode::MODE_TOOL_SERVER && m != Mode::MODE_UPDATE && m != Mode::MODE_FMT;
        for k in 1..argv.len() {
            if argv[k] == "--help" || argv[k] == "-h" {
                notify = false;
                break;
            }
        }
    }
    let rc = run(argv, Option::<LintTools>::None);
    if rc == 0 && notify {
        bupd::maybe_notify_update();
    }
    return rc;
}

/// Execute the Super-C CLI for `argv` with optional `[tools]` analyzer callback; returns exit code.
pub(package) fn run(argv: Vector<str>, tools: Option<LintTools>) i32 {
    // Phase 1: parse global environment defaults, subcommand mode, and mode-specific CLI flags.
    unsafe shim::sc_trace_install();
    let argc = argv.len();
    if argc > 0 {
        unsafe shim::sc_set_argv0(argv[0].ptr() as *const char);
    }
    let mut file = "";
    let mut out_bin = "";
    let mut proj_dir = "";
    let mut out_abs = String::new();
    let mut opt_report = "";
    let mut opt_report_abs = String::new();
    let opt_report_env = stdlib::get_env("SC_OPT_REPORT").unwrap_or(String::new());
    let mut layout_report = "";
    let mut layout_report_abs = String::new();
    let layout_report_env = stdlib::get_env("SC_LAYOUT_REPORT").unwrap_or(String::new());
    let mut emit_dts = "";
    let mut emit_dts_abs = String::new();
    let mut bg_link = "";
    let mut bg_header = "";
    let mut bg_incs = Vector::<String>::new();
    let mut bg_from = Vector::<String>::new();
    let mut bg_cflags = Vector::<String>::new();
    let mut bg_sysroot = "";
    let mut ts = pr::Launch { grantable: pr::CAP_ALL, max_frame: 64 << 20, max_workspaces: 8 };
    let mut ts_socket = "";
    let mut ts_stdio = false;
    let mut vendor_name = "";
    let mut vendor_dir = ".";
    let mut vendor_ref = "";
    let mut vendor_force = false;
    let mut update_check = false;
    let mut clean_full = false;
    let mut transpiler = "";
    let mut emit_c = false;
    let mut emit_sub = "";
    let mut manifest_dir = "";
    let mut emit_id: u64 = 0;

    let mode = if argc > 1 {
        subcommand(argv[1])
    } else {
        Mode::MODE_DEFAULT
    };
    let mut fmt_check = false;
    let mut fmt_simplify = false;
    let mut lint_fix = false;
    let mut lint_sc = false;
    let mut lint_proofs = false;
    let mut lint_docs = false;
    let mut doc_out: str = "";
    let mut doc_name: str = "";
    let mut doc_wasm: str = "";
    let mut doc_includes = Vector::<String>::new();
    let mut doc_std = false;
    let mut doc_private = false;
    let mut doc_markdown = false;
    let mut doc_llms: i32 = -1;
    let mut doc_open = false;
    let mut doc_check = false;
    let mut doc_test = false;
    let mut doc_inventory = false;
    let mut doc_excuses = false;
    let mut doc_strip = false;
    let mut doc_write = false;
    let mut doc_keep_triple = false;
    let mut doc_keep_header = false;
    let mut audit_std = false;
    let mut audit_json = false;
    let mut api_sub: str = "";
    let mut api_arg1: str = "";
    let mut api_arg2: str = "";
    let mut api_out: str = "";
    let mut api_json = false;
    let mut api_fail_breaking = false;
    let mut hotspot_static = false;
    let mut hotspot_block_counts = false;
    let mut hotspot_sample_flag = false;
    let mut hotspot_sample_hz: u64 = 999;
    let mut hotspot_std = false;
    let mut hotspot_cold = false;
    let mut hotspot_json = false;
    let mut hotspot_suggest = false;
    let mut hotspot_verbose = false;
    let mut hotspot_sort: u8 = hotspot::SORT_SELF;
    let mut hotspot_top: usize = 25;
    let mut hotspot_top_explicit = false;
    let mut hotspot_out: str = "";
    let mut hotspot_prof: str = "";
    let mut hotspot_args = Vector::<String>::new();
    let mut lir_emit_lir = false;
    let mut lir_verify_only = false;
    let mut lir_check_axioms = false;
    let mut lir_whole_program = false;
    let mut lir_pic = false;
    let mut inspect_lir = false;
    let mut inspect_opt_lir = false;
    let mut inspect_asm = false;
    let mut inspect_std = false;
    let mut inspect_json = false;
    let mut inspect_fn: str = "";
    let mut inspect_out: str = "";
    let mut bench_norun = false;
    let mut bench_filter: str = "";
    let mut bench_against: str = "";
    let mut extra = Vector::<usize>::new();
    let mut topts = TestOpts {
        enabled: false,
        jobs: 0,
        no_fork: false,
        quiet: false,
        filter: null,
        filter_file: null,
        shard: 0,
        shards: 0,
        timeout: -1,
        durations: null,
        record: false,
        record_to: null,
        no_run: false,
        no_build: false,
    };
    let mut co = CommonOpts {
        ce_steps: 0,
        ce_mem: 0,
        target: unsafe shim::sc_host_platform(),
        arch: unsafe shim::sc_host_arch(),
        bootstrap_tags: false,
        lint: true,
        bad: false,
        opt: bman::OPT_NONE,
    };
    let mut bo = BuildOpts { profile: "", out_dir: "", sysroot: "", jobs: 0, bin_sel: "", lib_sel: false };

    let mut i: usize = if mode == Mode::MODE_DEFAULT {
        1usize
    } else {
        2usize
    };
    switch mode {
        MODE_DEFAULT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg.starts_with("--emit-sub=") {
                    emit_sub = arg[11..];
                } else if arg == "--emit-c" {
                    emit_c = true;
                } else if arg.starts_with("--manifest-dir=") {
                    manifest_dir = arg[15..];
                } else if arg.starts_with("--emit-id=") {
                    emit_id = arg[10..].parse_u64().unwrap_or(0);
                    co.bad = co.bad || emit_id == 0;
                } else if arg.starts_with("--profile=") || arg.starts_with("--out-dir=") || arg.starts_with(
                    "--sysroot=",
                ) {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
            if emit_sub.len() == 0 && (manifest_dir.len() != 0 || emit_id != 0 || bo.profile.len() != 0 || bo.out_dir.len() != 0 || emit_c) {
                co.bad = true;
            }
        },
        MODE_BUILD | MODE_RELEASE => {
            while i < argc {
                let arg = argv[i];
                let common = co.common_flag(arg);
                if common || bo.build_flag(&mut co, arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        out_bin = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg.starts_with("--transpiler=") && arg.len() > 13 {
                    transpiler = arg[13..];
                } else if arg == "--emit-c" {
                    emit_c = true;
                } else if arg == "--opt-report" {
                    opt_report = "-";
                } else if arg.starts_with("--opt-report=") && arg.len() > 13 {
                    opt_report = arg[13..];
                } else if arg == "--layout-report" {
                    layout_report = "-";
                } else if arg.starts_with("--layout-report=") && arg.len() > 16 {
                    layout_report = arg[16..];
                } else if arg == "--emit-dts" {
                    emit_dts = "*";
                } else if arg.starts_with("--emit-dts=") && arg.len() > 11 {
                    emit_dts = arg[11..];
                } else if arg.starts_with("--") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
            if transpiler.len() != 0 && file.len() != 0 || emit_c && (out_bin.len() != 0 || bo.lib_sel || bo.bin_sel.len() != 0) {
                co.bad = true;
            }
            if file.len() != 0 && is_dir(file) {
                proj_dir = file;
                file = "";
            }
            if file.len() != 0 && out_bin.len() == 0 && !emit_c {
                out_bin = "a.out";
            }
            if mode == Mode::MODE_RELEASE {
                bo.profile = "release";
            }
        },
        MODE_FMT => {
            while i < argc {
                let arg = argv[i];
                if arg == "--check" {
                    fmt_check = true;
                } else if arg == "-s" || arg == "--simplify" {
                    fmt_simplify = true;
                } else if arg.starts_with("--jobs=") {
                    let v = arg[7..].parse_i32().unwrap_or(0);
                    if v < 1 {
                        co.bad = true;
                    } else {
                        bo.jobs = v as u32;
                    }
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_LINT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "--fix" {
                    lint_fix = true;
                } else if arg == "--const" {
                    lint_sc = true;
                } else if arg == "--proofs" {
                    lint_proofs = true;
                } else if arg == "--docs" {
                    lint_docs = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_COMMAND => {
            while i < argc {
                let arg = argv[i];
                let common = co.common_flag(arg);
                if common || bo.build_flag(&mut co, arg) {} else if file.len() == 0 && !arg.starts_with("--") {
                    file = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                co.bad = true;
            }
        },
        MODE_RUN => {
            while i < argc {
                let arg = argv[i];
                let common = co.common_flag(arg);
                if common || bo.build_flag(&mut co, arg) {} else {
                    co.reject(arg);
                }
                i = i + 1;
            }
        },
        MODE_CLEAN => {
            while i < argc {
                if argv[i].starts_with("--out-dir=") {
                    bo.out_dir = argv[i][10..];
                } else if argv[i] == "--full" {
                    clean_full = true;
                } else {
                    co.reject(argv[i]);
                }
                i = i + 1;
            }
        },
        MODE_TEST => {
            topts.enabled = true;
            while i < argc {
                let arg = argv[i];
                if !parse_test_flag(arg, &mut topts, &mut co.bad) {
                    let common = co.common_flag(arg);
                    if common || bo.build_flag(&mut co, arg) {} else if arg == "-o" {
                        if i + 1 < argc {
                            i = i + 1;
                            out_bin = argv[i];
                        } else {
                            co.bad = true;
                        }
                    } else if !arg.starts_with("-") && file.len() == 0 {
                        file = arg;
                    } else {
                        co.reject(arg);
                    }
                }
                i = i + 1;
            }
            if topts.no_run && topts.no_build || file.len() != 0 && topts.no_build || file.len() == 0 && out_bin.len() != 0 {
                co.bad = true;
            }
        },
        MODE_BENCH => {
            while i < argc {
                let arg = argv[i];
                if arg == "--no-run" {
                    bench_norun = true;
                } else if arg.starts_with("--filter=") {
                    bench_filter = arg[9..];
                } else if arg.starts_with("--against=") && arg.len() > 10 {
                    bench_against = arg[10..];
                } else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        out_bin = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else {
                    let common = co.common_flag(arg);
                    if common || bo.build_flag(&mut co, arg) {} else if !arg.starts_with("-") && file.len() == 0 {
                        file = arg;
                    } else {
                        co.reject(arg);
                    }
                }
                i = i + 1;
            }
            if file.len() == 0 && out_bin.len() != 0 {
                co.bad = true;
            }
        },
        MODE_LSP => {
            while i < argc {
                let a = argv[i];
                if a == "--capabilities" || a == "--version" || a == "--step" || a == "--stdio" || a == "install" || a == "uninstall" || a == "--uninstall" || a == "--all" || a == "--ask" || a == "--dry-run" || a.starts_with(
                    "--editor=",
                ) {} else if a == "--editor" && i + 1 < argc {
                    i = i + 1;
                } else if !co.common_flag(a) {
                    co.reject(a);
                }
                i = i + 1;
            }
        },
        MODE_NEW => {
            while i < argc {
                if !argv[i].starts_with("--") && file.len() == 0 {
                    file = argv[i];
                } else {
                    co.reject(argv[i]);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                co.bad = true;
            }
        },
        MODE_INIT => {
            if i < argc {
                co.reject(argv[i]);
            }
        },
        MODE_UPDATE => {
            while i < argc {
                let arg = argv[i];
                if arg == "--check" {
                    update_check = true;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
        },
        MODE_VENDOR => {
            while i < argc {
                let arg = argv[i];
                if arg.starts_with("--dir=") {
                    vendor_dir = arg[6..];
                } else if arg.starts_with("--ref=") {
                    vendor_ref = arg[6..];
                } else if arg == "--force" {
                    vendor_force = true;
                } else if !arg.starts_with("--") && file.len() == 0 {
                    file = arg;
                } else if !arg.starts_with("--") && vendor_name.len() == 0 {
                    vendor_name = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                co.bad = true;
            }
        },
        MODE_TOOL_SERVER => {
            while i < argc {
                let arg = argv[i];
                if arg == "--stdio" {
                    ts_stdio = true;
                } else if arg.starts_with("--socket=") && arg.len() > 9 {
                    ts_socket = arg[9..];
                } else if arg.starts_with("--grant=") {
                    ts.grantable = 0;
                    for name in arg[8..].split(",") {
                        let b = pr::cap_bit(name);
                        if b == 0 && name.len() != 0 {
                            co.reject(arg);
                        }
                        ts.grantable |= b;
                    }
                } else if arg.starts_with("--root=") && arg.len() > 7 {
                    ts.roots.push(String::from_str(arg[7..]));
                } else if arg.starts_with("--max-frame=") {
                    switch arg[12..].parse_u64() {
                        Some(n) if n > 0 => {
                            ts.max_frame = n as usize;
                        },
                        _ => co.reject(arg),
                    }
                } else if arg.starts_with("--max-workspaces=") {
                    switch arg[17..].parse_u64() {
                        Some(n) if n > 0 && n <= 1024 => {
                            ts.max_workspaces = n as usize;
                        },
                        _ => co.reject(arg),
                    }
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            co.bad = co.bad || ts_stdio == (ts_socket.len() != 0);
        },
        MODE_BINDGEN => {
            while i < argc {
                let arg = argv[i];
                if arg == "-o" && i + 1 < argc {
                    i = i + 1;
                    out_bin = argv[i];
                } else if arg.starts_with("--link=") {
                    bg_link = arg[7..];
                } else if arg.starts_with("--header=") {
                    bg_header = arg[9..];
                } else if arg.starts_with("--from=") {
                    bg_from.push(String::from_str(arg[7..]));
                } else if arg.starts_with("--cflag=") {
                    bg_cflags.push(String::from_str(arg[8..]));
                } else if arg.starts_with("-I") && arg.len() > 2 {
                    bg_incs.push(String::from_str(arg[2..]));
                } else if arg == "-I" && i + 1 < argc {
                    i = i + 1;
                    bg_incs.push(String::from_str(argv[i]));
                } else if arg.starts_with("--sysroot=") {
                    bg_sysroot = arg[10..];
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--target=") || arg.starts_with("--arch=") {
                    let _ = co.common_flag(arg);
                } else if !arg.starts_with("-") {
                    if file.len() == 0 {
                        file = arg;
                    } else {
                        extra.push(i);
                    }
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if file.len() == 0 {
                co.bad = true;
            }
        },
        MODE_AUDIT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "--std" {
                    audit_std = true;
                } else if arg == "--json" {
                    audit_json = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_API => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "--json" {
                    api_json = true;
                } else if arg == "--fail-on-breaking" {
                    api_fail_breaking = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg == "-o" && i + 1 < argc {
                    i = i + 1;
                    api_out = argv[i];
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if api_sub.len() == 0 {
                    api_sub = arg;
                } else if api_arg1.len() == 0 {
                    api_arg1 = arg;
                } else if api_arg2.len() == 0 {
                    api_arg2 = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if api_sub.len() == 0 {
                co.bad = true;
            }
        },
        MODE_HOTSPOT => {
            while i < argc {
                let arg = argv[i];
                if arg == "--" {
                    i = i + 1;
                    while i < argc {
                        hotspot_args.push(String::from_str(argv[i]));
                        i = i + 1;
                    }
                    break;
                }
                if co.common_flag(arg) || bo.build_flag(&mut co, arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        hotspot_out = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg == "--static" {
                    hotspot_static = true;
                } else if arg == "--block-counts" {
                    hotspot_block_counts = true;
                } else if arg == "--sample" {
                    hotspot_sample_flag = true;
                } else if arg.starts_with("--sample=") {
                    hotspot_sample_flag = true;
                    switch arg.slice(9, arg.len()).parse_u64() {
                        Some(v) => {
                            if v < 10 || v > 10000 {
                                co.bad = true;
                            } else {
                                hotspot_sample_hz = v;
                            }
                        },
                        None => {
                            co.bad = true;
                        },
                    }
                } else if arg == "--std" {
                    hotspot_std = true;
                } else if arg == "--cold" {
                    hotspot_cold = true;
                } else if arg == "--json" {
                    hotspot_json = true;
                } else if arg == "--suggest" {
                    hotspot_suggest = true;
                } else if arg == "--verbose" {
                    hotspot_verbose = true;
                } else if arg.starts_with("--sort=") {
                    let sv = arg.slice(7, arg.len());
                    if sv == "self" {
                        hotspot_sort = hotspot::SORT_SELF;
                    } else if sv == "incl" {
                        hotspot_sort = hotspot::SORT_INCL;
                    } else if sv == "calls" {
                        hotspot_sort = hotspot::SORT_CALLS;
                    } else {
                        co.bad = true;
                    }
                } else if arg.starts_with("--top=") {
                    switch arg.slice(6, arg.len()).parse_u64() {
                        Some(v) => {
                            hotspot_top = v as usize;
                            hotspot_top_explicit = true;
                        },
                        None => {
                            co.bad = true;
                        },
                    }
                } else if arg.starts_with("--profile-file=") {
                    hotspot_prof = arg.slice(15, arg.len());
                    if hotspot_prof.len() == 0 {
                        co.bad = true;
                    }
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    co.reject(arg);
                }
                i = i + 1;
            }
            if hotspot_sample_flag && hotspot_block_counts {
                co.bad = true;
            }
        },
        MODE_LIR => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        out_bin = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg == "--emit-lir" {
                    lir_emit_lir = true;
                } else if arg == "--verify-only" {
                    lir_verify_only = true;
                } else if arg == "--check-axioms" {
                    lir_check_axioms = true;
                } else if arg == "--whole-program" {
                    lir_whole_program = true;
                } else if arg == "--pic" {
                    lir_pic = true;
                } else if arg.starts_with("--") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
            if file.len() == 0 {
                co.bad = true;
            }
        },
        MODE_DOC => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if arg == "-o" && i + 1 < argc {
                    i = i + 1;
                    doc_out = argv[i];
                } else if arg.starts_with("--out-dir=") && arg.len() > 10 {
                    doc_out = arg[10..];
                } else if arg.starts_with("--name=") && arg.len() > 7 {
                    doc_name = arg[7..];
                } else if arg.starts_with("--wasm=") && arg.len() > 7 {
                    doc_wasm = arg[7..];
                } else if arg.starts_with("--include=") && arg.len() > 10 {
                    doc_includes.push(String::from_str(arg[10..]));
                } else if arg == "--open" {
                    doc_open = true;
                } else if arg == "--std" {
                    doc_std = true;
                } else if arg == "--private" {
                    doc_private = true;
                } else if arg == "--markdown" {
                    doc_markdown = true;
                } else if arg == "--llms-txt" {
                    doc_llms = 1;
                } else if arg == "--no-llms-txt" {
                    doc_llms = 0;
                } else if arg == "--check" {
                    doc_check = true;
                } else if arg == "--test" {
                    doc_test = true;
                } else if arg == "--inventory" {
                    doc_inventory = true;
                } else if arg == "--excuses" {
                    doc_excuses = true;
                } else if arg == "--strip" {
                    doc_strip = true;
                } else if arg == "--write" {
                    doc_write = true;
                } else if arg == "--keep-triple" {
                    doc_keep_triple = true;
                } else if arg == "--keep-header" {
                    doc_keep_header = true;
                } else if arg.starts_with("--jobs=") {
                    let _ = bo.build_flag(&mut co, arg);
                } else if arg.starts_with("--") {
                    co.reject(arg);
                } else if file.len() == 0 {
                    file = arg;
                } else {
                    extra.push(i);
                }
                i = i + 1;
            }
        },
        MODE_INSPECT => {
            while i < argc {
                let arg = argv[i];
                if co.common_flag(arg) {} else if bo.build_flag(&mut co, arg) {} else if arg == "-o" {
                    if i + 1 < argc {
                        i = i + 1;
                        inspect_out = argv[i];
                    } else {
                        co.bad = true;
                    }
                } else if arg == "--lir" {
                    inspect_lir = true;
                } else if arg == "--opt-lir" {
                    inspect_opt_lir = true;
                } else if arg == "--asm" {
                    inspect_asm = true;
                } else if arg == "--std" {
                    inspect_std = true;
                } else if arg == "--json" {
                    inspect_json = true;
                } else if arg.starts_with("--fn=") && arg.len() > 5 {
                    inspect_fn = arg[5..];
                } else if arg.starts_with("-") || file.len() != 0 {
                    co.reject(arg);
                } else {
                    file = arg;
                }
                i = i + 1;
            }
        },
    }
    if !topts.enabled && (topts.jobs != 0 || topts.no_fork || topts.filter != null || topts.shards != 0 || topts.durations != null || topts.record) {
        co.bad = true;
    }
    for k in 1..argc {
        if argv[k] == "--" {
            break;
        }
        if argv[k] == "--help" || argv[k] == "-h" {
            print_usage(stdio::stdout());
            return 0;
        }
    }
    if mode == Mode::MODE_TEST && file.len() != 0 && topts.record && topts.record_to == null && topts.durations == null {
        eprintln(
            "error: a script's --test-record-durations needs a file: --test-record-durations=F or --test-durations=F",
        );
        return 1;
    }
    if opt_report.len() == 0 && (mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE) && opt_report_env.len() != 0 {
        opt_report = opt_report_env.as_str();
    }
    if opt_report.len() != 0 && opt_report != "-" && !path::is_absolute(opt_report) {
        opt_report_abs = canon_cwd();
        opt_report_abs.push_byte(b'/');
        opt_report_abs.push_str(opt_report);
        opt_report = opt_report_abs.as_str();
    }
    if layout_report.len() == 0 && (mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE) && layout_report_env.len() != 0 {
        layout_report = layout_report_env.as_str();
    }
    if layout_report.len() != 0 && layout_report != "-" && !path::is_absolute(layout_report) {
        layout_report_abs = canon_cwd();
        layout_report_abs.push_byte(b'/');
        layout_report_abs.push_str(layout_report);
        layout_report = layout_report_abs.as_str();
    }
    if emit_dts.len() != 0 && emit_dts != "-" && emit_dts != "*" && !path::is_absolute(emit_dts) {
        emit_dts_abs = canon_cwd();
        emit_dts_abs.push_byte(b'/');
        emit_dts_abs.push_str(emit_dts);
        emit_dts = emit_dts_abs.as_str();
    }
    if co.diag_json {
        if co.diag_json_path.len() != 0 && !path::is_absolute(&co.diag_json_path) {
            let mut abs = canon_cwd();
            abs.push_byte(b'/');
            abs.push_string(&co.diag_json_path);
            co.diag_json_path = abs;
        }
        diag::enable_json(&co.diag_json_path);
    }
    if co.deny_warnings {
        diag::enable_warn_as_error();
    }
    if proj_dir.len() != 0 {
        if out_bin.len() != 0 && !path::is_absolute(out_bin) {
            out_abs = canon_cwd();
            out_abs.push_byte(b'/');
            out_abs.push_str(out_bin);
            out_bin = out_abs.as_str();
        }
        if process::set_current_dir(proj_dir).is_err() {
            eprintln("error: cannot enter '{}'", proj_dir);
            return 1;
        }
    }
    let manifest_mode = (mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE) && file.len() == 0 || mode == Mode::MODE_COMMAND || mode == Mode::MODE_RUN || mode == Mode::MODE_CLEAN || mode == Mode::MODE_TEST && file.len() == 0 || mode == Mode::MODE_BENCH && file.len() == 0;
    if manifest_mode {
        chdir_to_manifest();
    }
    if mode == Mode::MODE_DEFAULT && emit_sub.len() == 0 && file.len() != 0 && !co.bad {
        eprintln(
            "error: '{}' needs a command: `super-c build {}` builds it (`--emit-c`: its C tree), `super-c test {}` runs its @test functions",
            file,
            file,
            file,
        );
        return 1;
    }
    // Phase 2: validate argument combinations, acquire jobserver slots, and dispatch by subcommand.
    if co.bad || file.len() == 0 && mode == Mode::MODE_DEFAULT {
        if co.rejected.len() != 0 {
            eprintln("error: unexpected argument '{}'", co.rejected);
        }
        print_usage(stdio::stderr());
        return 1;
    }
    // Resolve `jobs == 0` here before parallel frontier gates; single-threaded WASI runs serially,
    // while WASI with `+atomics` runs in-process worker threads without a cross-process jobserver.
    let jobs_wanted = if bo.jobs != 0 {
        bo.jobs
    } else {
        bsys::cpu_count()
    };
    let jobs = if PLATFORM == Platform::Wasm {
        if (scpu::CpuFeatures { bits: TARGET_FEATURES }).has(scpu::Feature::Atomics) {
            jobs_wanted.max(1u32)
        } else {
            1u32
        }
    } else {
        unsafe shim::sc_jobserver_init(jobs_wanted as i32);
        (unsafe shim::sc_jobserver_claim(jobs_wanted as i32)) as u32
    };
    let mut paths = Vector::<String>::new();
    if mode == Mode::MODE_FMT || mode == Mode::MODE_LINT || mode == Mode::MODE_AUDIT || mode == Mode::MODE_DOC {
        if file.len() == 0 {
            paths = project_paths();
        } else {
            paths.push(String::from_str(file));
            for k in 0..extra.len() {
                paths.push(String::from_str(argv[*extra.at(k)]));
            }
        }
    }
    if mode == Mode::MODE_NEW {
        if is_dir(file) {
            eprintln("new: '{}' already exists", file);
            return 1;
        }
        let mut e = file.len();
        while e > 0 && file[e - 1] == b'/' {
            e = e - 1;
        }
        return bsys::scaffold_project(file, loader::basename_of(file.slice(0, e)));
    }
    if mode == Mode::MODE_VENDOR {
        return bsys::vendor_dep(vendor_dir, file, vendor_name, vendor_ref, vendor_force);
    }
    if mode == Mode::MODE_BINDGEN {
        let mut bg_paths = Vector::<String>::new();
        bg_paths.push(String::from_str(file));
        for k in 0..extra.len() {
            bg_paths.push(String::from_str(argv[*extra.at(k)]));
        }
        let rc = bindgen::run(
            &bg_paths,
            out_bin,
            bg_link,
            bg_header,
            &bg_incs,
            &bg_from,
            &bg_cflags,
            co.target,
            co.arch,
            bg_sysroot,
            jobs,
        );
        return rc;
    }
    if mode == Mode::MODE_INIT {
        let cwd = canon_cwd();
        return bsys::scaffold_project(".", loader::basename_of(&cwd));
    }
    if mode == Mode::MODE_UPDATE {
        if update_check {
            return bupd::run_check();
        }
        return bupd::run_update();
    }
    let arg0: *const char = if argc > 0 {
        argv[0].ptr() as *const char
    } else {
        "super-c".ptr() as *const char
    };
    let std_dir = exe_std_dir(arg0);
    let mut cerr = String::new();
    let mut cpu_set = tgt::baseline(co.target, co.arch);
    if !cf::level(&co.target_cpu, co.arch, true, &mut cpu_set, &mut cerr) {
        eprintln("error: {}", cerr.as_str());
        return 1;
    }
    if mode == Mode::MODE_FMT {
        if fmt_simplify {
            if fmt_check {
                eprintln("fmt: '--check' and '-s' do not combine");
                return 1;
            }
            unsafe FMT_SIMPLIFY = true;
            let src = lint_project(&paths, file.len() == 0, &co, &bo, cpu_set, &std_dir, false, false, jobs);
            unsafe FMT_SIMPLIFY = false;
            if src != 0 {
                if jobs != 1 {
                    prt::shutdown();
                }
                return 1;
            }
        }
        return run_fmt_paths(&paths, fmt_check, jobs);
    }
    if mode == Mode::MODE_LINT {
        let whole = file.len() == 0;
        if whole && tools.is_none() && has_manifest(".") && stdlib::getenv("SC_TOOLS_RUN") == null {
            let tmo = bman::load("build.toml", co.bootstrap_tags);
            if tmo.is_none() {
                return 1;
            }
            let tm = tmo.unwrap();
            if tm.tools.len() != 0 {
                let tcx = bsys::BuildCtx {
                    jobs: jobs,
                    std_dir: std_dir.as_str(),
                    ce_steps: if co.ce_steps != 0 {
                        co.ce_steps
                    } else {
                        tm.ce_steps
                    },
                    ce_mem: if co.ce_mem != 0 {
                        co.ce_mem
                    } else {
                        tm.ce_mem
                    },
                    target: co.target,
                    bootstrap_tags: co.bootstrap_tags,
                    lint: co.lint,
                    deny_warnings: co.deny_warnings,
                    transpiler: "",
                    target_features: co.target_features.as_str(),
                    simd_width: co.simd_width,
                    simd_dispatch: co.simd_dispatch.as_str(),
                    sysroot: "",
                    opt_report: "",
                    layout_report: "",
                    emit_dts: "",
                };
                return bsys::manifest_tools(&tm, &argv, &tcx);
            }
        }
        unsafe LINT_PROOFS = lint_proofs;
        unsafe LINT_DOCS = lint_docs;
        unsafe LINT_NTC = &co.no_trusted_code;
        unsafe LINT_FCAP = &co.forbid_capabilities;
        let rc = lint_project(&paths, whole, &co, &bo, cpu_set, &std_dir, lint_fix, lint_sc, jobs);
        if jobs != 1 {
            prt::shutdown();
        }
        unsafe LINT_NTC = null;
        unsafe LINT_FCAP = null;
        if whole {
            if let Some(t) = tools {
                let sd = std_dir.as_str();
                let tr = t(sd);
                if rc == 0 {
                    return tr;
                }
            }
        }
        return rc;
    }
    if mode == Mode::MODE_AUDIT {
        return audit_run(&paths, file.len() == 0, &co, &bo, cpu_set, &std_dir, audit_std, audit_json, jobs);
    }
    if mode == Mode::MODE_API {
        return api_run(api_sub, api_arg1, api_arg2, api_out, api_json, api_fail_breaking, &co, cpu_set, &std_dir, jobs);
    }
    if mode == Mode::MODE_HOTSPOT {
        return hotspot_run(
            file,
            &co,
            &bo,
            cpu_set,
            &std_dir,
            jobs,
            hotspot_static,
            hotspot_block_counts,
            hotspot_sample_hz,
            hotspot_std,
            hotspot_cold,
            hotspot_json,
            hotspot_suggest,
            hotspot_verbose,
            hotspot_sort,
            hotspot_top,
            hotspot_top_explicit,
            hotspot_out,
            hotspot_prof,
            &hotspot_args,
        );
    }
    if mode == Mode::MODE_LIR {
        return run_lir(
            file,
            out_bin,
            &co,
            jobs,
            lir_emit_lir,
            lir_verify_only,
            lir_check_axioms,
            lir_whole_program,
            lir_pic,
        );
    }
    if mode == Mode::MODE_DOC {
        return doc_run(
            &paths,
            &doc_includes,
            file.len() == 0,
            &co,
            &std_dir,
            jobs,
            doc_out,
            doc_name,
            doc_wasm,
            doc_std,
            doc_private,
            doc_markdown,
            doc_llms,
            doc_open,
            doc_check,
            doc_test,
            doc_inventory,
            doc_excuses,
            doc_strip,
            doc_write,
            doc_keep_triple,
            doc_keep_header,
        );
    }
    if mode == Mode::MODE_INSPECT {
        return inspect_run(
            file,
            &co,
            &bo,
            cpu_set,
            &std_dir,
            jobs,
            inspect_lir,
            inspect_opt_lir,
            inspect_asm,
            inspect_std,
            inspect_json,
            inspect_fn,
            inspect_out,
        );
    }
    if emit_sub.len() != 0 {
        if manifest_dir.len() != 0 {
            if process::set_current_dir(manifest_dir).is_err() {
                eprintln("error: cannot enter '{}'", manifest_dir);
                return 1;
            }
        }
        let mo = bman::load("build.toml", co.bootstrap_tags);
        if mo.is_none() {
            return 1;
        }
        let mut man = mo.unwrap();
        man.arch = co.arch;
        man.target = co.target;
        man.override_profiles(co.opt, co.cg_on, co.cg_off);
        if co.target_cpu.len() != 0 {
            man.target_cpu = co.target_cpu.clone();
        }
        if !bsys::check_features(&man, &co.target_features) {
            return 1;
        }
        if bo.out_dir.len() != 0 {
            man.out_dir = String::from_str(bo.out_dir);
        }
        let cx = bsys::BuildCtx {
            jobs: jobs,
            std_dir: std_dir.as_str(),
            ce_steps: if co.ce_steps != 0 {
                co.ce_steps
            } else {
                man.ce_steps
            },
            ce_mem: if co.ce_mem != 0 {
                co.ce_mem
            } else {
                man.ce_mem
            },
            target: co.target,
            bootstrap_tags: co.bootstrap_tags,
            lint: co.lint,
            deny_warnings: co.deny_warnings,
            transpiler: "",
            target_features: co.target_features.as_str(),
            simd_width: co.simd_width,
            simd_dispatch: co.simd_dispatch.as_str(),
            sysroot: bo.sysroot,
            opt_report: opt_report,
            layout_report: layout_report,
            emit_dts: emit_dts,
        };
        return bsys::manifest_emit(&man, bo.profile, file, emit_sub, &cx, emit_id, emit_c);
    }
    if mode == Mode::MODE_TOOL_SERVER {
        ts.std_dir = std_dir.clone();
        if ts_stdio {
            return tsrv::run_stdio(ts);
        }
        return tsrv::run_socket(ts, ts_socket);
    }
    if mode == Mode::MODE_LSP {
        let mut force_stdio = false;
        for i in 2..argv.len() {
            if argv[i] == "--capabilities" {
                let caps = lsp_srv::capabilities_with(true, true, true);
                println("{}", caps.as_str());
                return 0;
            }
            if argv[i] == "--version" {
                println("{}", M"({"name":"super-c lsp","version":"0.3"})");
                return 0;
            }
            if argv[i] == "--step" {
                return lsp_srv::init_step_session(&std_dir, co.target);
            }
            if argv[i] == "--stdio" {
                force_stdio = true;
            }
        }
        let inst_opts = lsp_inst::parse_install_opts(&argv);
        if inst_opts.explicit_subcmd || !force_stdio && lsp_tui::is_interactive_tty() {
            return lsp_inst::run_install_cli(&inst_opts);
        }
        let rc = lsp_srv::run(&std_dir, co.target);
        return rc;
    }
    if manifest_mode {
        let mo = bman::load("build.toml", co.bootstrap_tags);
        let mut rc = 1;
        if !mo.is_none() {
            let mut man = mo.unwrap();
            man.arch = co.arch;
            man.target = co.target;
            man.override_profiles(co.opt, co.cg_on, co.cg_off);
            if co.target_cpu.len() != 0 {
                man.target_cpu = co.target_cpu.clone();
            }
            for k in 0..co.no_trusted_code.len() {
                man.no_trusted_code.push(co.no_trusted_code.at(k).clone());
            }
            for k in 0..co.forbid_capabilities.len() {
                man.forbid_capabilities.push(co.forbid_capabilities.at(k).clone());
            }
            if !bsys::check_features(&man, &co.target_features) {
                return 1;
            }
            let cx = bsys::BuildCtx {
                jobs: jobs,
                std_dir: std_dir.as_str(),
                ce_steps: if co.ce_steps != 0 {
                    co.ce_steps
                } else {
                    man.ce_steps
                },
                ce_mem: if co.ce_mem != 0 {
                    co.ce_mem
                } else {
                    man.ce_mem
                },
                target: co.target,
                bootstrap_tags: co.bootstrap_tags,
                lint: co.lint,
                deny_warnings: co.deny_warnings,
                transpiler: transpiler,
                target_features: co.target_features.as_str(),
                simd_width: co.simd_width,
                simd_dispatch: co.simd_dispatch.as_str(),
                sysroot: bo.sysroot,
                opt_report: opt_report,
                layout_report: layout_report,
                emit_dts: emit_dts,
            };
            if bo.out_dir.len() != 0 {
                man.out_dir = String::from_str(bo.out_dir);
            }
            let hooked = mode == Mode::MODE_BUILD || mode == Mode::MODE_RELEASE || mode == Mode::MODE_RUN;
            if hooked && man.hooks.len() != 0 && stdlib::getenv("SC_TOOLS_RUN") == null {
                rc = bsys::manifest_tools(&man, &argv, &cx);
            } else if mode == Mode::MODE_CLEAN {
                rc = bsys::manifest_clean(&man, clean_full);
            } else if mode == Mode::MODE_TEST {
                topts.enabled = true;
                rc = bsys::manifest_test(&man, bo.profile, &cx, &topts);
            } else if mode == Mode::MODE_BENCH {
                rc = bsys::manifest_bench(&man, bo.profile, bench_norun, bench_filter, bench_against, &cx);
            } else if mode == Mode::MODE_COMMAND {
                rc = bsys::manifest_run(&man, file, bo.profile, &cx);
            } else if mode == Mode::MODE_RUN {
                rc = bsys::manifest_run_bin(&man, bo.profile, out_bin, bo.bin_sel, &cx);
            } else if emit_c {
                rc = bsys::manifest_emit_c(&man, bo.profile, &cx);
            } else if out_bin.len() != 0 && bo.lib_sel {
                eprintln("error: -o names one binary; --lib builds the library targets");
                rc = 1;
            } else if out_bin.len() != 0 {
                rc = bsys::manifest_build(&man, bo.profile, out_bin, bo.bin_sel, &cx);
            } else {
                rc = bsys::manifest_build_all(&man, bo.profile, bo.bin_sel, bo.lib_sel, &cx);
            }
        }
        return rc;
    }
    let mut feats = cpu_set;
    let mut ferr = String::new();
    if !cf::apply(&co.target_features, co.target, co.arch, true, &mut feats, &mut ferr) {
        eprintln("error: {}", ferr.as_str());
        return 1;
    }
    if bo.bin_sel.len() != 0 || bo.lib_sel || transpiler.len() != 0 {
        eprintln("error: --bin, --lib and --transpiler need build.toml; '{}' builds alone", file);
        return 1;
    }
    if mode == Mode::MODE_BENCH {
        let cx = bsys::BuildCtx {
            jobs: jobs,
            std_dir: std_dir.as_str(),
            ce_steps: co.ce_steps,
            ce_mem: co.ce_mem,
            target: co.target,
            bootstrap_tags: co.bootstrap_tags,
            lint: false,
            deny_warnings: co.deny_warnings,
            transpiler: "",
            target_features: co.target_features.as_str(),
            simd_width: co.simd_width,
            simd_dispatch: co.simd_dispatch.as_str(),
            sysroot: bo.sysroot,
            opt_report: opt_report,
            layout_report: layout_report,
            emit_dts: emit_dts,
        };
        return bsys::script_bench(
            file,
            out_bin,
            bo.profile,
            bench_norun,
            bench_filter,
            bench_against,
            bo.out_dir,
            co.arch,
            co.opt,
            co.cg_on,
            co.cg_off,
            &co.target_cpu,
            &cx,
        );
    }
    let so = script::ScriptOpts {
        path: file,
        std_dir: std_dir.as_str(),
        ce_steps: co.ce_steps,
        ce_mem: co.ce_mem,
        topts: &topts,
        out_bin: out_bin,
        target: co.target,
        arch: co.arch,
        features: cf::close(feats),
        simd_width: co.simd_width,
        simd_dispatch: co.simd_dispatch.as_str(),
        bootstrap_tags: co.bootstrap_tags,
        lint: co.lint,
        jobs: jobs,
        out_dir: bo.out_dir,
        sysroot: bo.sysroot,
        profile: bo.profile,
        opt: co.opt,
        cg_on: co.cg_on,
        cg_off: co.cg_off,
        lir_out: null,
        opt_report: opt_report,
        layout_report: layout_report,
        emit_dts: emit_dts,
        no_trusted_code: &co.no_trusted_code,
        forbid_capabilities: &co.forbid_capabilities,
    };
    let rc = script::run_script(&so);
    return rc;
}
