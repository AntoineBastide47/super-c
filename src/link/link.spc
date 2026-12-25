// The project's own linker: it links the native backend's objects with the system's shared libraries,
// taking a link command in the C driver's syntax as its input (the build's, and `-Wl,` options of
// build.toml). A command with a flag it does not know fails the link.
import link::macho as lm;
import link::elf as le;
import link::pe;
import link::wasm as lw;
import link::ar;
import link::util as lu;
import module::loader as loader;
import target::table as tgt;
import target::native as nat;
import bindgen::ctarget as ct;
import ast::ast as ast;

/// Archive objects `objs` into static library `out` for target `os`; LINKED, or FAILED with the reason in
/// `why`.
pub(package) fn archive(os: i32, out: str, objs: &Vector<String>, why: &mut String) i32 {
    return ast::pick(!ar::archive(nat::obj_kind(os), out, objs, why), FAILED, LINKED);
}

/// Outcomes of `link_args`.
pub(package) const LINKED: i32 = 1;
pub(package) const NOT_SERVED: i32 = 0;
pub(package) const FAILED: i32 = -1;

// What a C compiler's link command asks for.
struct Cmd {
    pub(package) out: String,
    pub(package) objs: Vector<String>,
    pub(package) libs: Vector<String>,
    pub(package) dirs: Vector<String>,
    pub(package) fworks: Vector<String>,
    pub(package) fdirs: Vector<String>,
    pub(package) sysroot: String,
    pub(package) shared: bool,
    pub(package) install: String,
    pub(package) strip: bool,
    pub(package) jobs: u32,
    pub(package) stack: u64, // the main thread's stack reserve (PE), 0: the default
    pub(package) wasm_stack: u64, // wasm: the stack's size (`-z stack-size=`), 0: the default
    pub(package) stack_first: bool, // wasm: the stack before the data
    pub(package) no_entry: bool, // wasm: reactor/freestanding module (`--no-entry`, no `_start`)
    pub(package) gc: bool, // drop what no root reaches (`-dead_strip`, `--gc-sections`)
    pub(package) fold: bool, // one copy of identical functions whose address nothing takes (`--icf=safe`)
    /// A shared library's export list (`-Wl,-exported_symbols_list,`, `-Wl,--version-script=`, a `.def`
    /// input): the globals it exports, as the image spells them; None: every default-visibility global.
    pub(package) exports: Option<Set<String>>,
    pub(package) mem: *mut lu::Mem, // the objects held in memory (`lu::take_held`)
}

/// Link for target `(os, isa)` what link command `args` names (its objects, libraries, flags and output, in
/// the C compiler driver's spelling: `-o`, `-l`, `-L`, `-framework`, `-shared`, `--sysroot=`, `-Wl,` flags),
/// leaving out the local symbols and the debug information when `strip`, with `jobs` workers (1: no task
/// pool; else the caller shuts the pool down after). An object `mem` holds (null: none) is read from it,
/// which lets it go. LINKED; NOT_SERVED when the target or an argument is outside what this linker does
/// (`why` names it); FAILED with the reason in `why`.
pub(package) fn link_args(
    os: i32,
    isa: i32,
    args: &Vector<String>,
    strip: bool,
    jobs: u32,
    mem: *mut lu::Mem,
    why: &mut String,
) i32 {
    let fmt = nat::own_linker(os, isa);
    if fmt == nat::LINK_NONE {
        why.push_str("no own linker for the target");
        return NOT_SERVED;
    }
    let mut c = Cmd {
        out: String::new(),
        objs: Vector::<String>::new(),
        libs: Vector::<String>::new(),
        dirs: Vector::<String>::new(),
        fworks: Vector::<String>::new(),
        fdirs: Vector::<String>::new(),
        sysroot: String::new(),
        shared: false,
        install: String::new(),
        strip: strip,
        jobs: jobs,
        stack: 0,
        wasm_stack: 0,
        stack_first: false,
        no_entry: false,
        gc: false,
        fold: false,
        exports: None,
        mem: mem,
    };
    let r = parse(args, &mut c, why);
    if r != LINKED {
        return r;
    }
    if fmt == nat::LINK_MACHO {
        return macho(os, isa, &mut c, why);
    }
    if fmt == nat::LINK_PE {
        return coff(os, isa, &mut c, why);
    }
    if fmt == nat::LINK_WASM {
        return wasm(&mut c, why);
    }
    if c.no_entry {
        why.push_str("flag '-Wl,--no-entry'");
        return NOT_SERVED;
    }
    if c.stack != 0 || c.wasm_stack != 0 || c.stack_first {
        why.push_str("a stack size");
        return NOT_SERVED;
    }
    return elf(os, isa, &mut c, fmt == nat::LINK_ELF_A64, why);
}

fn parse(args: &Vector<String>, c: &mut Cmd, why: &mut String) i32 {
    let n = args.len();
    let mut i: usize = 0;
    // Each step consumes one argument, or a flag and its value.
    while i < n {
        let a = args[i].as_str();
        i += 1;
        let next = if i < n {
            args[i].as_str()
        } else {
            ""
        };
        if !a.starts_with("-") && a.ends_with(".def") {
            if !read_exports(a, 2, c, why) {
                return NOT_SERVED;
            }
            continue;
        }
        if !a.starts_with("-") {
            if !a.ends_with(".o") && !a.ends_with(".obj") && !ar::is_archive(a) {
                why.format_into("input '{}'", a);
                return NOT_SERVED;
            }
            c.objs.push(String::from_str(a));
            continue;
        }
        if a == "-o" {
            c.out = String::from_str(next);
            i += 1;
        } else if a == "--sysroot" {
            c.sysroot = String::from_str(next);
            i += 1;
        } else if a.starts_with("--sysroot=") {
            c.sysroot = String::from_str(a.slice(10, a.len()));
        } else if a == "-framework" {
            c.fworks.push(String::from_str(next));
            i += 1;
        } else if a.starts_with("-l") && a.len() > 2 {
            c.libs.push(String::from_str(a.slice(2, a.len())));
        } else if a == "-L" || a == "-F" {
            if a == "-L" {
                c.dirs.push(String::from_str(next));
            } else {
                c.fdirs.push(String::from_str(next));
            }
            i += 1;
        } else if a.starts_with("-L") {
            c.dirs.push(String::from_str(a.slice(2, a.len())));
        } else if a.starts_with("-F") {
            c.fdirs.push(String::from_str(a.slice(2, a.len())));
        } else if a == "-shared" || a == "-dynamiclib" {
            c.shared = true;
        } else if a.starts_with("-Wl,-install_name,") {
            c.install = String::from_str(a.slice(18, a.len()));
        } else if a.starts_with("-Wl,-soname,") {
            c.install = String::from_str(a.slice(12, a.len()));
        } else if a.starts_with("-Wl,--stack,") || a.starts_with("-Wl,-z,stack-size=") {
            let is_wasm = a.starts_with("-Wl,-z,");
            let v = lu::parse_dec(a.slice(ast::pick(is_wasm, 18usize, 12usize), a.len()));
            if v.is_none() {
                why.format_into("flag '{}'", a);
                return NOT_SERVED;
            }
            if is_wasm {
                c.wasm_stack = v.unwrap();
            } else {
                c.stack = v.unwrap();
            }
        } else if a == "-Wl,--stack-first" {
            c.stack_first = true;
        } else if a == "-Wl,--no-entry" {
            c.no_entry = true;
        } else if a == "-Wl,--export-dynamic" {
            // Export all defined globals in reactor/shared wasm modules (default when exports is None).
        } else if a.starts_with("-Wl,--export=") && a.len() > 13 {
            let nm = String::from_str(a.slice(13, a.len()));
            switch &mut c.exports {
                Some(set) => {
                    set.insert(nm);
                },
                None => {
                    let mut set = Set::<String>::new();
                    set.insert(nm);
                    c.exports = Some(set);
                },
            }
        } else if a.starts_with("-Wl,-exported_symbols_list,") {
            if !read_exports(a.slice(27, a.len()), 0, c, why) {
                return NOT_SERVED;
            }
        } else if a.starts_with("-Wl,--version-script=") {
            if !read_exports(a.slice(21, a.len()), 1, c, why) {
                return NOT_SERVED;
            }
        } else if a == "-Wl,--strip-all" {
            c.strip = true;
        } else if a == "-Wl,-dead_strip" || a == "-Wl,--gc-sections" {
            c.gc = true;
        } else if a == "-Wl,--icf=safe" {
            c.fold = true;
        } else if a.starts_with("-Wl,-O") && a.len() == 7 && a.byte_at(6) >= b'0' && a.byte_at(6) <= b'9' {
            // lld's string tail merging: an output size level only.
        } else {
            why.format_into("flag '{}'", a);
            return NOT_SERVED;
        }
    }
    if c.out.len() == 0 || c.objs.len() == 0 {
        why.push_str("no output or no object");
        return NOT_SERVED;
    }
    return LINKED;
}

// Read export list `path` into `c.exports`: `form` 0 a Mach-O list (a name per line), 1 a version script
// whose `global:` names the exports and whose `local:` is `*`, 2 a module-definition file of `EXPORTS` and a
// name per line. False with `why` set when the file does not read or has another form.
fn read_exports(path: str, form: u8, c: &mut Cmd, why: &mut String) bool {
    let text = switch loader::read_file(path) {
        Some(t) => t,
        None => {
            why.format_into("export list '{}' does not read", path);
            return false;
        },
    };
    let mut names = Set::<String>::new();
    // The version script's part: 0 before `global:`, 1 its names, 2 after `local:`.
    let mut part: u8 = 0;
    let mut ok = true;
    for raw in text.as_str().lines() {
        let line = raw.trim();
        if line.len() == 0 {
            continue;
        }
        if form == 0 {
            names.insert(String::from_str(line));
        } else if form == 2 {
            if part == 0 {
                ok = ok && line == "EXPORTS";
                part = 1;
            } else {
                names.insert(String::from_str(line));
            }
        } else if line == "{" || line == "};" {
            ok = ok && line == "{" == (part == 0);
        } else if line == "global:" {
            ok = ok && part == 0;
            part = 1;
        } else if line == "local: *;" {
            ok = ok && part == 1;
            part = 2;
        } else {
            ok = ok && part == 1 && line.ends_with(";") && line.len() > 1;
            names.insert(String::from_str(line.slice(0, line.len() - 1)));
        }
    }
    if !ok || form == 1 && part != 2 {
        why.format_into("export list '{}'", path);
        return false;
    }
    c.exports = Some(names);
    return true;
}

fn macho(os: i32, isa: i32, c: &mut Cmd, why: &mut String) i32 {
    let mut o = lm::Opts {
        out: replace(&mut c.out, String::new()),
        kind: ast::pick(c.shared, lm::K_DYLIB, lm::K_EXE),
        install: replace(&mut c.install, String::new()),
        objs: replace(&mut c.objs, Vector::<String>::new()),
        libs: replace(&mut c.libs, Vector::<String>::new()),
        dirs: replace(&mut c.dirs, Vector::<String>::new()),
        fworks: replace(&mut c.fworks, Vector::<String>::new()),
        fdirs: replace(&mut c.fdirs, Vector::<String>::new()),
        sdk: replace(&mut c.sysroot, String::new()),
        strip: c.strip,
        jobs: c.jobs,
        dead_strip: c.gc,
        fold: c.fold,
        exports: replace(&mut c.exports, Option::<Set<String>>::None),
        mem: c.mem,
    };
    if o.kind == lm::K_DYLIB && o.install.len() == 0 {
        o.install = o.out.clone();
    }
    if o.sdk.len() == 0 {
        let t = tgt::target_of(os, isa).unwrap();
        if !ct::apple_sdk(&t, &mut o.sdk) {
            why.push_str("no macOS SDK (set SDKROOT or DEVELOPER_DIR)");
            return FAILED;
        }
    }
    return ast::pick(!lm::link(&o, why), FAILED, LINKED);
}

fn elf(os: i32, isa: i32, c: &mut Cmd, a64: bool, why: &mut String) i32 {
    // A cross link finds the target's C library only under the sysroot its command names.
    if c.sysroot.len() == 0 && (os != tgt::host_os() || isa != tgt::host_isa()) {
        why.push_str("a cross link without a sysroot");
        return NOT_SERVED;
    }
    // A shared library's name: the one its command gives it, else its file's.
    let mut soname = replace(&mut c.install, String::new());
    if c.shared && soname.len() == 0 {
        soname.push_str(lu::basename(&c.out));
    }
    let o = le::Opts {
        out: replace(&mut c.out, String::new()),
        kind: ast::pick(c.shared, le::K_SHARED, le::K_EXE),
        soname: soname,
        objs: replace(&mut c.objs, Vector::<String>::new()),
        libs: replace(&mut c.libs, Vector::<String>::new()),
        dirs: replace(&mut c.dirs, Vector::<String>::new()),
        sysroot: replace(&mut c.sysroot, String::new()),
        a64: a64,
        strip: c.strip,
        gc: c.gc,
        fold: c.fold,
        exports: replace(&mut c.exports, Option::<Set<String>>::None),
        mem: c.mem,
        jobs: c.jobs,
    };
    return ast::pick(!le::link(&o, why), FAILED, LINKED);
}

// The C library's parts on wasm, which `std::rt::libc` is: a link that names them needs nothing more.
const WASM_OWN_LIBS: []str = ["c", "m", "pthread", "dl", "rt"];

fn wasm(c: &mut Cmd, why: &mut String) i32 {
    c.libs.retain(
        fn(l: &String) bool {
            for j in 0..WASM_OWN_LIBS.len() {
                if l.as_str() == WASM_OWN_LIBS[j] {
                    return false;
                }
            }
            return true;
        },
    );
    // Each other library: `lib<name>.a` in a `-L` directory.
    let mut libs = Vector::<String>::new();
    for i in 0..c.libs.len() {
        let mut found = false;
        for d in 0..c.dirs.len() {
            let p = format("{}/lib{}.a", c.dirs[d].as_str(), c.libs[i].as_str());
            if !found && lu::is_file(&p) {
                libs.push(p);
                found = true;
            }
        }
        if !found {
            why.format_into("library '-l{}'", c.libs[i].as_str());
            return NOT_SERVED;
        }
    }
    let o = lw::Opts {
        out: replace(&mut c.out, String::new()),
        objs: replace(&mut c.objs, Vector::<String>::new()),
        libs: libs,
        stack: c.wasm_stack,
        stack_first: c.stack_first,
        shared: c.shared,
        no_entry: c.no_entry,
        strip: c.strip,
        gc: c.gc,
        fold: c.fold,
        exports: replace(&mut c.exports, Option::<Set<String>>::None),
        mem: c.mem,
    };
    return ast::pick(!lw::link(&o, why), FAILED, LINKED);
}

fn coff(os: i32, isa: i32, c: &mut Cmd, why: &mut String) i32 {
    // After the `-L` directories, the mingw-w64 tree's (winpthreads' `libpthread.a`), as its driver
    // searches them.
    let _ = ct::mingw_lib_dirs(os, isa, &c.sysroot, &mut c.dirs);
    let o = pe::Opts {
        out: replace(&mut c.out, String::new()),
        shared: c.shared,
        objs: replace(&mut c.objs, Vector::<String>::new()),
        libs: replace(&mut c.libs, Vector::<String>::new()),
        dirs: replace(&mut c.dirs, Vector::<String>::new()),
        strip: c.strip,
        stack: c.stack,
        gc: c.gc,
        fold: c.fold,
        exports: replace(&mut c.exports, Option::<Set<String>>::None),
        mem: c.mem,
        jobs: c.jobs,
    };
    // The system's DLLs: on a Windows host, or in a directory the command names.
    if !pe::has_dlls(&o, why) {
        return NOT_SERVED;
    }
    return ast::pick(!pe::link(&o, why), FAILED, LINKED);
}
