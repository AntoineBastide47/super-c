// Driver for `super-c doc`: loads project (and optional std) modules via `module::loader`,
// builds a deterministic `DocSite` IR, and writes HTML, Markdown, and `llms.txt` outputs.
// In `check_only` mode, validates doc structure and intra-doc links without emitting files.
import doc::html as html;
import doc::model as model;
import driver::lint_doc as ldoc;
import driver::util as dutil;
import driver_shim as shim;
import ir::cpu_features as cf;
import module::loader as loader;
import std::platform::process as process;
import target::table as tgt;
import utils::errors as diag;

/// CLI configuration for `super-c doc` controlling output directory, guide paths, visibility, and formats.
pub(package) struct DocOpts {
    pub(package) out_dir: String,
    pub(package) site_name: String,
    pub(package) guide_paths: Vector<String>,
    pub(package) include_std: bool,
    pub(package) include_private: bool,
    pub(package) emit_markdown: bool,
    pub(package) emit_llms: bool,
    pub(package) open_browser: bool,
    pub(package) check_only: bool,
    pub(package) jobs: u32,
    pub(package) std_dir: String,
    pub(package) wasm_path: String,
    pub(package) target: i32,
    pub(package) arch: i32,
    pub(package) ce_steps: u32,
    pub(package) ce_mem: u64,
}

pub(package) fn default_opts() DocOpts {
    return DocOpts {
        out_dir: String::from_str("build/doc"),
        site_name: String::from_str("Documentation"),
        guide_paths: Vector::<String>::new(),
        include_std: false,
        include_private: false,
        emit_markdown: false,
        emit_llms: true,
        open_browser: false,
        check_only: false,
        jobs: 1,
        std_dir: String::new(),
        wasm_path: String::new(),
        target: unsafe shim::sc_host_platform(),
        arch: unsafe shim::sc_host_arch(),
        ce_steps: 0,
        ce_mem: 0,
    };
}

fn index_html_path(out_dir: str) String {
    let mut end = out_dir.len();
    while end > 1 && (out_dir[end - 1] == b'/' || out_dir[end - 1] == b'\\') {
        end -= 1;
    }
    return format("{}/index.html", out_dir.slice(0, end));
}

fn open_in_browser(path: str) i32 {
    if PLATFORM != Platform::MacOS && PLATFORM != Platform::Linux && PLATFORM != Platform::Windows {
        eprintln("doc: --open is not supported on this platform ({})", path);
        return 1;
    }
    let mut argv = Vector::<str>::new();
    let mut launcher: str = "";
    if PLATFORM == Platform::MacOS {
        launcher = "open";
        argv.push("open");
        argv.push(path);
    } else if PLATFORM == Platform::Linux {
        launcher = "xdg-open";
        argv.push("xdg-open");
        argv.push(path);
    } else {
        launcher = "cmd";
        argv.push("cmd");
        argv.push("/c");
        argv.push("start");
        argv.push("");
        argv.push(path);
    }
    let mut cmd = process::Command::new(argv[0..argv.len()]);
    cmd.stdin = process::Redirect::Null;
    switch process::spawn(cmd) {
        Ok(mut ch) => {
            switch ch.wait() {
                Ok(st) => {
                    let rc = dutil::exit_code(st);
                    if rc != 0 {
                        eprintln("doc: failed to open '{}' with {} (exit {})", path, launcher, rc);
                        return 1;
                    }
                    return 0;
                },
                Err(_) => {
                    eprintln("doc: failed to wait for {} on '{}'", launcher, path);
                    return 1;
                },
            }
        },
        Err(_) => {
            eprintln("doc: failed to launch '{}' for '{}'", launcher, path);
            return 1;
        },
    }
}

/// Load `files`, filter for target platform, and build `DocSite`.
/// Errors: returns `(1, empty)` if loading fails.
pub(package) fn load_and_build_site(files: &Vector<String>, root_dir: str, alt_dir: str, opts: &DocOpts) (
    i32,
    model::DocSite
) {
    let sname = if opts.site_name.len() != 0 {
        opts.site_name.as_str()
    } else {
        "Documentation"
    };
    if files.len() == 0 && opts.guide_paths.len() == 0 {
        eprintln("doc: no source files provided");
        return 1, model::empty_site(sname);
    }
    if files.len() == 0 {
        let mut site = model::empty_site(sname);
        if model::load_guide_paths(&mut site, &opts.guide_paths) != 0 {
            return 1, model::empty_site(sname);
        }
        return 0, site;
    }

    let target = if opts.target >= 0 {
        opts.target
    } else {
        unsafe shim::sc_host_platform()
    };
    let arch = if opts.arch >= 0 {
        opts.arch
    } else {
        unsafe shim::sc_host_arch()
    };
    let lf = cf::close(tgt::baseline(target, arch));
    loader::set_load_target(arch, lf);

    let jobs = if opts.jobs == 0 {
        1u32
    } else {
        opts.jobs
    };
    loader::set_load_jobs(jobs);
    defer {
        loader::set_load_jobs(1);
    }

    let rdir = if root_dir.len() != 0 {
        root_dir
    } else {
        loader::dirname_of(files.at(0).as_str())
    };
    let mut p = loader::package_load_prelude(
        rdir,
        alt_dir,
        &opts.std_dir,
        target,
        Vector::<String>::new(),
        Vector::<String>::new(),
    );
    p.arch = arch;
    p.features = lf;
    p.jobs = jobs;
    let _ = p.load_modules_batch(files, rdir, alt_dir, target);
    if !p.ok {
        return 1, model::empty_site(sname);
    }
    p.platform_filter(target);
    let mut site = model::build_site(&p, sname, opts.include_std, opts.include_private);
    if opts.guide_paths.len() != 0 && model::load_guide_paths(&mut site, &opts.guide_paths) != 0 {
        return 1, model::empty_site(sname);
    }
    return 0, site;
}

/// Load `files` and emit the doc site, or validate via `driver::lint_doc` when `opts.check_only`.
/// Errors: returns 1 on load, validation, or write failure; 0 on success.
pub(package) fn run_doc_files(files: &Vector<String>, root_dir: str, alt_dir: str, opts: &DocOpts) i32 {
    if opts.check_only {
        let sname = if opts.site_name.len() != 0 {
            opts.site_name.as_str()
        } else {
            "Documentation"
        };
        if files.len() == 0 && opts.guide_paths.len() == 0 {
            eprintln("doc: no source files provided");
            return 1;
        }
        if files.len() == 0 {
            let mut site = model::empty_site(sname);
            if model::load_guide_paths(&mut site, &opts.guide_paths) != 0 {
                return 1;
            }
            return 0;
        }
        let target = if opts.target >= 0 {
            opts.target
        } else {
            unsafe shim::sc_host_platform()
        };
        let arch = if opts.arch >= 0 {
            opts.arch
        } else {
            unsafe shim::sc_host_arch()
        };
        let lf = cf::close(tgt::baseline(target, arch));
        loader::set_load_target(arch, lf);
        let jobs = if opts.jobs == 0 {
            1u32
        } else {
            opts.jobs
        };
        loader::set_load_jobs(jobs);
        defer {
            loader::set_load_jobs(1);
        }
        let rdir = if root_dir.len() != 0 {
            root_dir
        } else {
            loader::dirname_of(files.at(0).as_str())
        };
        let mut p = loader::package_load_prelude(
            rdir,
            alt_dir,
            &opts.std_dir,
            target,
            Vector::<String>::new(),
            Vector::<String>::new(),
        );
        p.arch = arch;
        p.features = lf;
        p.jobs = jobs;
        let _ = p.load_modules_batch(files, rdir, alt_dir, target);
        if !p.ok {
            return 1;
        }
        p.platform_filter(target);
        let mut site = model::build_site(&p, sname, opts.include_std, opts.include_private);
        if opts.guide_paths.len() != 0 && model::load_guide_paths(&mut site, &opts.guide_paths) != 0 {
            return 1;
        }
        let mut had_warn = false;
        for m in 0..p.modules.len() {
            if !p.modules[m].has_ast || p.modules[m].prelude {
                continue;
            }
            if !opts.include_std && (p.modules[m].pkg == loader::PKG_STD || p.modules[m].pkg == loader::PKG_FFI) {
                continue;
            }
            let mut errs = diag::Errors::new();
            ldoc::check_module(&p, m, &mut errs, false);
            if errs.has_warnings() || errs.has_errors() {
                errs.finalize(p.source_of(m), &p.modules[m].file);
                errs.log();
                had_warn = true;
            }
        }
        return if had_warn {
            1
        } else {
            0
        };
    }
    let (rc, site) = load_and_build_site(files, root_dir, alt_dir, opts);
    if rc != 0 {
        return rc;
    }
    let wrc = html::write_site_with_opts(
        &site,
        &opts.out_dir,
        opts.emit_markdown,
        opts.emit_llms,
        &opts.wasm_path,
        &opts.std_dir,
        opts.jobs,
    );
    if wrc != 0 {
        return wrc;
    }
    let idx = index_html_path(&opts.out_dir);
    println("doc: wrote {}", idx.as_str());
    if opts.open_browser {
        return open_in_browser(&idx);
    }
    return 0;
}
