// Out-of-the-box editor LSP installer and uninstaller (`super-c lsp` / `super-c lsp install`).
// Implements a detect-or-ask workflow:
// 1. Detects the active host editor from environment variables and the parent-process chain.
// 2. Outside an editor terminal (or with `--ask`), scans installed editors and runs the
//    interactive checklist TUI (`lsp::install_tui`) with Space/a/Esc/Enter controls.
// 3. Configures config-only editors (Neovim, Helix, Emacs 29+, Kate) idempotently and installs
//    self-contained extensions for VS Code / Cursor / Windsurf (bundled `.vsix`) and Zed.
import driver::util as dutil;
import lsp::install_assets as assets;
import lsp::install_tui as tui;
import std::compress::checksum as cksum;
import std::compress::deflate::inflate as inflate;
import lsp::json as j;
import std::platform::env;
import std::platform::fs;
import std::platform::process;

/// Supported editors for `super-c lsp` setup.
@derive(Copy, Eq)
pub(package) enum Editor {
    Neovim,
    Helix,
    Emacs,
    Kate,
    VSCode,
    Cursor,
    Windsurf,
    Zed,
}

const EDITOR_COUNT: usize = 8;

pub(package) const fn all_editors() [Editor; 8] {
    return [
        Editor::Neovim,
        Editor::Helix,
        Editor::Emacs,
        Editor::Kate,
        Editor::VSCode,
        Editor::Cursor,
        Editor::Windsurf,
        Editor::Zed,
    ];
}

pub(package) const fn editor_name(ed: Editor) str<'static> {
    return switch ed {
        Editor::Neovim => "Neovim",
        Editor::Helix => "Helix",
        Editor::Emacs => "Emacs",
        Editor::Kate => "Kate",
        Editor::VSCode => "VS Code",
        Editor::Cursor => "Cursor",
        Editor::Windsurf => "Windsurf",
        Editor::Zed => "Zed",
    };
}

pub(package) fn parse_editor(raw: str) Option<Editor> {
    let s = to_lower_ascii(raw);
    let k = s.as_str();
    if k == "neovim" || k == "nvim" {
        return Some(Neovim);
    }
    if k == "helix" || k == "hx" {
        return Some(Helix);
    }
    if k == "emacs" {
        return Some(Emacs);
    }
    if k == "kate" {
        return Some(Kate);
    }
    if k == "vscode" || k == "code" || k == "vs-code" || k == "codium" {
        return Some(VSCode);
    }
    if k == "cursor" {
        return Some(Cursor);
    }
    if k == "windsurf" {
        return Some(Windsurf);
    }
    if k == "zed" {
        return Some(Zed);
    }
    return None;
}

/// Snapshot of environment signals and ancestor process paths used for host-editor detection.
pub(package) struct HostProbe {
    pub(package) term_program: String,
    pub(package) bundle_id: String,
    pub(package) nvim: String,
    pub(package) nvim_listen: String,
    pub(package) inside_emacs: String,
    pub(package) zed_term: String,
    pub(package) vscode_ipc: String,
    pub(package) vscode_askpass_node: String,
    pub(package) vscode_askpass_main: String,
    pub(package) cursor_marker: String,
    pub(package) windsurf_marker: String,
    pub(package) konsole_dbus: String,
    pub(package) in_mux: bool,
    pub(package) ancestors: Vector<String>,
}

extend HostProbe {
    pub(package) fn empty() HostProbe {
        return HostProbe {
            term_program: String::new(),
            bundle_id: String::new(),
            nvim: String::new(),
            nvim_listen: String::new(),
            inside_emacs: String::new(),
            zed_term: String::new(),
            vscode_ipc: String::new(),
            vscode_askpass_node: String::new(),
            vscode_askpass_main: String::new(),
            cursor_marker: String::new(),
            windsurf_marker: String::new(),
            konsole_dbus: String::new(),
            in_mux: false,
            ancestors: Vector::<String>::new(),
        };
    }
}

/// Pure, unit-testable host-editor classifier operating on a [`HostProbe`].
pub(package) fn detect_host_from_probe(p: &HostProbe) Option<Editor> {
    if p.in_mux {
        return None;
    }
    if p.nvim.len() != 0 || p.nvim_listen.len() != 0 {
        return Some(Neovim);
    }
    if p.inside_emacs.len() != 0 {
        return Some(Emacs);
    }
    let tp = to_lower_ascii(&p.term_program);
    let bid = to_lower_ascii(&p.bundle_id);
    if p.zed_term.len() != 0 || tp.as_str() == "zed" || contains_str(&bid, "dev.zed.zed") {
        return Some(Zed);
    }
    if tp.as_str() == "kate" {
        return Some(Kate);
    }

    // Disambiguate VS Code / Cursor / Windsurf (all three commonly set TERM_PROGRAM=vscode).
    let has_vsc_env = tp.as_str() == "vscode" || tp.as_str() == "windsurf" || tp.as_str() == "cursor" || p.vscode_ipc.len() != 0 || p.cursor_marker.len() != 0 || p.windsurf_marker.len() != 0 || contains_str(
        &bid,
        "vscode",
    ) || contains_str(&bid, "vscodium") || contains_str(&bid, "cursor") || contains_str(
        &bid,
        "todesktop.230313mzl4w4u92",
    ) || contains_str(&bid, "windsurf") || contains_str(&bid, "codeium");

    if has_vsc_env {
        if tp.as_str() == "cursor" || p.cursor_marker.len() != 0 || contains_str(&bid, "cursor") || contains_str(
            &bid,
            "todesktop.230313mzl4w4u92",
        ) || contains_ci(&p.vscode_askpass_node, "cursor") || contains_ci(&p.vscode_askpass_main, "cursor") || contains_ci(
            &p.vscode_ipc,
            "cursor",
        ) {
            return Some(Cursor);
        }
        if tp.as_str() == "windsurf" || p.windsurf_marker.len() != 0 || contains_str(&bid, "windsurf") || contains_str(
            &bid,
            "codeium",
        ) || contains_ci(&p.vscode_askpass_node, "windsurf") || contains_ci(&p.vscode_askpass_main, "windsurf") || contains_ci(
            &p.vscode_ipc,
            "windsurf",
        ) {
            return Some(Windsurf);
        }
        for i in 0..p.ancestors.len() {
            let a = to_lower_ascii(&p.ancestors[i]);
            if contains_str(&a, "cursor") {
                return Some(Cursor);
            }
            if contains_str(&a, "windsurf") {
                return Some(Windsurf);
            }
        }
        return Some(VSCode);
    }

    // Walk ancestor process executables (stops at tmux/screen).
    for i in 0..p.ancestors.len() {
        let base = path_basename_lower(&p.ancestors[i]);
        let b = base.as_str();
        if b == "tmux" || b == "screen" {
            return None;
        }
        if b == "nvim" || b == "nvim.exe" {
            return Some(Neovim);
        }
        if b == "emacs" || b == "emacs.exe" || b.starts_with("emacs-") {
            return Some(Emacs);
        }
        if b == "zed" || b == "zed.exe" || b == "zed-editor" {
            return Some(Zed);
        }
        if b == "kate" || b == "kate.exe" {
            return Some(Kate);
        }
        if b == "cursor" || b == "cursor.exe" || contains_ci(&p.ancestors[i], "cursor.app") {
            return Some(Cursor);
        }
        if b == "windsurf" || b == "windsurf.exe" || contains_ci(&p.ancestors[i], "windsurf.app") {
            return Some(Windsurf);
        }
        if b == "code" || b == "code.exe" || b == "code-insiders" || b == "codium" || contains_ci(
            &p.ancestors[i],
            "visual studio code.app",
        ) {
            return Some(VSCode);
        }
    }

    let _ = &p.konsole_dbus;
    return None;
}

/// Environment and path overrides enabling 100% isolated unit tests without touching user configs.
pub(package) struct InstallEnv {
    pub(package) home: String,
    pub(package) xdg_config: String,
    pub(package) xdg_data: String,
    pub(package) local_app_data: String,
    pub(package) app_data: String,
    pub(package) path_env: String,
    pub(package) server_cmd: String,
    pub(package) visual_editor: String,
    pub(package) is_macos: bool,
    pub(package) is_windows: bool,
    pub(package) dry_run: bool,
    pub(package) skip_cli_spawn: bool,
    pub(package) skip_system_apps: bool,
}

/// Detected editor metadata shown in the TUI and used during install/uninstall.
pub(package) struct FoundEditor {
    pub(package) editor: Editor,
    pub(package) already_installed: bool,
    pub(package) cli_path: String,
    pub(package) target_summary: String,
    pub(package) is_default_editor: bool,
}

/// Outcome of installing or uninstalling one editor integration.
pub(package) struct InstallOutcome {
    pub(package) editor: Editor,
    pub(package) ok: bool,
    pub(package) message: String,
}

/// Parsed CLI options for `super-c lsp [install|uninstall] ...`.
pub(package) struct InstallOpts {
    pub(package) uninstall: bool,
    pub(package) all: bool,
    pub(package) ask: bool,
    pub(package) dry_run: bool,
    pub(package) explicit_subcmd: bool,
    pub(package) editors: Vector<Editor>,
    pub(package) bad_arg: String,
}

extend InstallOpts {
    pub(package) fn new() InstallOpts {
        return InstallOpts {
            uninstall: false,
            all: false,
            ask: false,
            dry_run: false,
            explicit_subcmd: false,
            editors: Vector::<Editor>::new(),
            bad_arg: String::new(),
        };
    }
}

/// Parse `super-c lsp ...` installer arguments starting at index 2 (`argv[2..]`).
pub(package) fn parse_install_opts(argv: []str) InstallOpts {
    let mut opts = InstallOpts::new();
    let mut i: usize = 2;
    while i < argv.len() {
        let a = argv[i];
        if a == "install" {
            opts.explicit_subcmd = true;
        } else if a == "uninstall" {
            opts.explicit_subcmd = true;
            opts.uninstall = true;
        } else if a == "--uninstall" {
            opts.explicit_subcmd = true;
            opts.uninstall = true;
        } else if a == "--all" {
            opts.explicit_subcmd = true;
            opts.all = true;
        } else if a == "--ask" {
            opts.explicit_subcmd = true;
            opts.ask = true;
        } else if a == "--dry-run" {
            opts.explicit_subcmd = true;
            opts.dry_run = true;
        } else if a.starts_with("--editor=") {
            opts.explicit_subcmd = true;
            let list = a.slice(9, a.len());
            if !parse_editor_list(list, &mut opts.editors) {
                opts.bad_arg = String::from_str(a);
                return opts;
            }
        } else if a == "--editor" && i + 1 < argv.len() {
            opts.explicit_subcmd = true;
            i += 1;
            if !parse_editor_list(argv[i], &mut opts.editors) {
                opts.bad_arg = String::from_str(argv[i]);
                return opts;
            }
        }
        i += 1;
    }
    return opts;
}

fn parse_editor_list(list: str, out: &mut Vector<Editor>) bool {
    if list.len() == 0 {
        return false;
    }
    let mut start: usize = 0;
    for i in 0..=list.len() {
        if i == list.len() || list.byte_at(i) == b',' {
            let tok = trim_ascii(list.slice(start, i));
            if tok.len() == 0 {
                return false;
            }
            let ed = switch parse_editor(tok) {
                Some(v) => v,
                None => {
                    return false;
                },
            };
            push_unique_editor(out, ed);
            start = i + 1;
        }
    }
    return out.len() > 0;
}

fn push_unique_editor(out: &mut Vector<Editor>, ed: Editor) {
    for i in 0..out.len() {
        if out[i] == ed {
            return;
        }
    }
    out.push(ed);
}

fn env_str(name: str) String {
    return switch env::get(name) {
        Ok(Some(v)) => v,
        _ => String::new(),
    };
}

@platform(macos | ios)
extern "C" {
    fn proc_pidinfo(pid: i32, flavor: i32, arg: u64, buffer: *mut void, buffersize: i32) i32;
    fn proc_pidpath(pid: i32, buffer: *mut void, buffersize: u32) i32;
}

@platform(macos | ios)
fn collect_ancestors() Vector<String> {
    let mut out = Vector::<String>::new();
    let mut pid: i32 = switch process::pid() {
        Ok(p) => p as i32,
        Err(_) => {
            return out;
        },
    };
    for _ in 0..16 {
        let mut bsd: [u8; 136] = [0; 136];
        let r = unsafe proc_pidinfo(pid, 3, 0, (&mut bsd[0]) as *mut u8, 136);
        if r < 20 {
            break;
        }
        // `pbi_ppid` sits at byte offset 16 (u32 little-endian) in `struct proc_bsdinfo`.
        let ppid = bsd[16] as u32 | bsd[17] as u32 << 8 | bsd[18] as u32 << 16 | bsd[19] as u32 << 24;
        if ppid <= 1 || ppid as i32 == pid {
            break;
        }
        let mut path_buf: [u8; 4096] = [0; 4096];
        let n = unsafe proc_pidpath(ppid as i32, (&mut path_buf[0]) as *mut u8, 4096);
        if n > 0 {
            let mut s = String::with_capacity(n as usize);
            for k in 0..n as usize {
                s.push_byte(path_buf[k]);
            }
            out.push(s);
        }
        pid = ppid as i32;
    }
    return out;
}

@platform(linux | android)
fn collect_ancestors() Vector<String> {
    let mut out = Vector::<String>::new();
    let mut pid: u32 = switch process::pid() {
        Ok(p) => p,
        Err(_) => {
            return out;
        },
    };
    for _ in 0..16 {
        let stat_path = format("/proc/{}/stat", pid);
        let stat_txt = switch read_text_file(&stat_path) {
            Some(s) => s,
            None => {
                break;
            },
        };
        let ppid = switch parse_linux_ppid(&stat_txt) {
            Some(p) => p,
            None => {
                break;
            },
        };
        if ppid <= 1 || ppid == pid {
            break;
        }
        let exe_link = format("/proc/{}/exe", ppid);
        if let Ok(target) = fs::readlink(&exe_link) {
            out.push(target);
        } else {
            let comm_path = format("/proc/{}/comm", ppid);
            if let Some(c) = read_text_file(&comm_path) {
                out.push(String::from_str(trim_ascii(&c)));
            }
        }
        pid = ppid;
    }
    return out;
}

@platform(windows)
extern "C" "windows.h" {
    fn CloseHandle(h: *mut void) i32;
}

@platform(windows)
extern "C" "tlhelp32.h" {
    @import("PROCESSENTRY32W")
    struct PROCESSENTRY32W {
        pub dwSize: u32,
        pub cntUsage: u32,
        pub th32ProcessID: u32,
        pub th32DefaultHeapID: usize,
        pub th32ModuleID: u32,
        pub cntThreads: u32,
        pub th32ParentProcessID: u32,
        pub pcPriClassBase: i32,
        pub dwFlags: u32,
        pub szExeFile: [u16; 260],
    }
    fn CreateToolhelp32Snapshot(flags: u32, pid: u32) *mut void;
    fn Process32FirstW(snap: *mut void, entry: *mut PROCESSENTRY32W) i32;
    fn Process32NextW(snap: *mut void, entry: *mut PROCESSENTRY32W) i32;
}

@platform(windows)
fn collect_ancestors() Vector<String> {
    let mut out = Vector::<String>::new();
    let self_pid = switch process::pid() {
        Ok(p) => p,
        Err(_) => {
            return out;
        },
    };
    // TH32CS_SNAPPROCESS = 0x2; INVALID_HANDLE_VALUE = (HANDLE)-1.
    let snap = unsafe CreateToolhelp32Snapshot(2u32, 0u32);
    if snap == null || snap as usize == 18446744073709551615usize {
        return out;
    }
    let mut pids = Vector::<u32>::new();
    let mut ppids = Vector::<u32>::new();
    let mut names = Vector::<String>::new();
    let mut entry = PROCESSENTRY32W {
        dwSize: sizeof(PROCESSENTRY32W) as u32,
        cntUsage: 0,
        th32ProcessID: 0,
        th32DefaultHeapID: 0,
        th32ModuleID: 0,
        cntThreads: 0,
        th32ParentProcessID: 0,
        pcPriClassBase: 0,
        dwFlags: 0,
        szExeFile: [0; 260],
    };
    if unsafe Process32FirstW(snap, &mut entry) != 0 {
        for _ in 0..8192 {
            let mut nm = String::new();
            for k in 0..260usize {
                let cu = entry.szExeFile[k];
                if cu == 0 {
                    break;
                }
                if cu < 128 {
                    nm.push_byte(cu as u8);
                }
            }
            pids.push(entry.th32ProcessID);
            ppids.push(entry.th32ParentProcessID);
            names.push(nm);
            if unsafe Process32NextW(snap, &mut entry) == 0 {
                break;
            }
        }
    }
    let _ = unsafe CloseHandle(snap);

    let mut cur = self_pid;
    for _ in 0..16 {
        let mut parent: u32 = 0;
        for i in 0..pids.len() {
            if pids[i] == cur {
                parent = ppids[i];
                break;
            }
        }
        if parent == 0 || parent == cur {
            break;
        }
        for i in 0..pids.len() {
            if pids[i] == parent {
                out.push(names[i].clone());
                break;
            }
        }
        cur = parent;
    }
    return out;
}

@platform(wasm)
fn collect_ancestors() Vector<String> {
    return Vector::<String>::new();
}

pub(package) const fn parse_linux_ppid(stat_txt: str) Option<u32> {
    let mut rparen = stat_txt.len();
    while rparen > 0 {
        rparen -= 1;
        if stat_txt.byte_at(rparen) == b')' {
            break;
        }
    }
    if rparen == 0 || stat_txt.byte_at(rparen) != b')' {
        return None;
    }
    // After `) ` comes single-char state, space, then ppid digits.
    let mut i = rparen + 1;
    while i < stat_txt.len() && stat_txt.byte_at(i) == b' ' {
        i += 1;
    }
    while i < stat_txt.len() && stat_txt.byte_at(i) != b' ' {
        i += 1;
    }
    while i < stat_txt.len() && stat_txt.byte_at(i) == b' ' {
        i += 1;
    }
    let start = i;
    let mut v: u32 = 0;
    while i < stat_txt.len() {
        let c = stat_txt.byte_at(i);
        if c < b'0' || c > b'9' {
            break;
        }
        v = v * 10 + (c - b'0') as u32;
        i += 1;
    }
    if i == start {
        return None;
    }
    return Some(v);
}

fn collect_host_probe() HostProbe {
    let mut p = HostProbe::empty();
    p.term_program = env_str("TERM_PROGRAM");
    p.bundle_id = env_str("__CFBundleIdentifier");
    p.nvim = env_str("NVIM");
    p.nvim_listen = env_str("NVIM_LISTEN_ADDRESS");
    p.inside_emacs = env_str("INSIDE_EMACS");
    p.zed_term = env_str("ZED_TERM");
    p.vscode_ipc = env_str("VSCODE_IPC_HOOK_CLI");
    p.vscode_askpass_node = env_str("VSCODE_GIT_ASKPASS_NODE");
    p.vscode_askpass_main = env_str("VSCODE_GIT_ASKPASS_MAIN");
    p.cursor_marker = env_str("CURSOR_TRACE_ID");
    if p.cursor_marker.len() == 0 {
        p.cursor_marker = env_str("CURSOR_CLI");
    }
    if p.cursor_marker.len() == 0 {
        p.cursor_marker = env_str("CURSOR_AGENT");
    }
    p.windsurf_marker = env_str("WINDSURF_IPC_HOOK");
    if p.windsurf_marker.len() == 0 {
        p.windsurf_marker = env_str("CODEIUM_IPC_HOOK");
    }
    p.konsole_dbus = env_str("KONSOLE_DBUS_SERVICE");
    p.in_mux = env_str("TMUX").len() != 0 || env_str("STY").len() != 0;
    p.ancestors = collect_ancestors();
    return p;
}

/// Detect the editor hosting the current terminal, if any.
pub(package) fn detect_host_editor() Option<Editor> {
    let probe = collect_host_probe();
    return detect_host_from_probe(&probe);
}

@platform(macos | ios)
const fn host_is_macos() bool {
    return true;
}

@platform(linux | android | windows | wasm)
const fn host_is_macos() bool {
    return false;
}

@platform(windows)
const fn host_is_windows() bool {
    return true;
}

@platform(!windows)
const fn host_is_windows() bool {
    return false;
}

extend InstallEnv {
    pub(package) fn from_system(dry_run: bool) InstallEnv {
        let is_win = host_is_windows();
        let is_mac = host_is_macos();
        let mut home = env_str("HOME");
        if home.len() == 0 && is_win {
            home = env_str("USERPROFILE");
        }
        let mut xdg_cfg = env_str("XDG_CONFIG_HOME");
        if xdg_cfg.len() == 0 && home.len() != 0 {
            xdg_cfg = join2(&home, ".config", is_win);
        }
        let mut xdg_data = env_str("XDG_DATA_HOME");
        if xdg_data.len() == 0 && home.len() != 0 {
            xdg_data = join3(&home, ".local", "share", is_win);
        }
        let local_app = env_str("LOCALAPPDATA");
        let app_data = env_str("APPDATA");
        let path_env = env_str("PATH");
        let mut vis = env_str("VISUAL");
        if vis.len() == 0 {
            vis = env_str("EDITOR");
        }

        // Prefer plain `super-c` when it resolves on PATH; otherwise pin the running binary path.
        let mut server_cmd = String::from_str("super-c");
        let found_on_path = find_on_path(&path_env, "super-c", is_win);
        if found_on_path.len() == 0 {
            let exe = dutil::exe_path();
            if exe.len() != 0 {
                server_cmd = exe;
            }
        }

        return InstallEnv {
            home: home,
            xdg_config: xdg_cfg,
            xdg_data: xdg_data,
            local_app_data: local_app,
            app_data: app_data,
            path_env: path_env,
            server_cmd: server_cmd,
            visual_editor: vis,
            is_macos: is_mac,
            is_windows: is_win,
            dry_run: dry_run,
            skip_cli_spawn: false,
            skip_system_apps: false,
        };
    }

    fn nvim_plugin_path(self: &Self) String {
        let base = if self.is_windows && self.local_app_data.len() != 0 {
            join2(&self.local_app_data, "nvim", true)
        } else {
            join2(&self.xdg_config, "nvim", self.is_windows)
        };
        return join3(&base, "plugin", "super_c.lua", self.is_windows);
    }

    fn nvim_config_dir(self: &Self) String {
        if self.is_windows && self.local_app_data.len() != 0 {
            return join2(&self.local_app_data, "nvim", true);
        }
        return join2(&self.xdg_config, "nvim", self.is_windows);
    }

    fn helix_config_dir(self: &Self) String {
        if self.is_windows && self.app_data.len() != 0 {
            return join2(&self.app_data, "helix", true);
        }
        return join2(&self.xdg_config, "helix", self.is_windows);
    }

    fn helix_languages_path(self: &Self) String {
        let dir = self.helix_config_dir();
        return join2(&dir, "languages.toml", self.is_windows);
    }

    fn emacs_config_dir(self: &Self) String {
        let xdg_e = join2(&self.xdg_config, "emacs", self.is_windows);
        if path_exists(&xdg_e) {
            return xdg_e;
        }
        if self.is_windows && self.app_data.len() != 0 {
            let ad = join2(&self.app_data, ".emacs.d", true);
            if path_exists(&ad) {
                return ad;
            }
        }
        return join2(&self.home, ".emacs.d", self.is_windows);
    }

    fn kate_lsp_settings_path(self: &Self) String {
        if self.is_windows && self.local_app_data.len() != 0 {
            return join3(&self.local_app_data, "kate", "lspclient/settings.json", true);
        }
        if self.is_macos {
            let lib = join3(&self.home, "Library", "Application Support", false);
            return join3(&lib, "kate", "lspclient/settings.json", false);
        }
        return join3(&self.xdg_config, "kate", "lspclient/settings.json", false);
    }

    fn kate_syntax_path(self: &Self) String {
        if self.is_windows && self.local_app_data.len() != 0 {
            return join3(&self.local_app_data, "org.kde.syntax-highlighting", "syntax/super-c.xml", true);
        }
        if self.is_macos {
            let lib = join3(&self.home, "Library", "Application Support", false);
            return join3(&lib, "org.kde.syntax-highlighting", "syntax/super-c.xml", false);
        }
        return join3(&self.xdg_data, "org.kde.syntax-highlighting", "syntax/super-c.xml", false);
    }

    fn vscode_family_ext_root(self: &Self, ed: Editor) String {
        let dot = switch ed {
            Editor::Cursor => ".cursor",
            Editor::Windsurf => ".windsurf",
            _ => ".vscode",
        };
        return join3(&self.home, dot, "extensions", self.is_windows);
    }

    fn vscode_family_ext_dir(self: &Self, ed: Editor) String {
        let root = self.vscode_family_ext_root(ed);
        let name = format("{}-{}", assets::vscode_ext_id(), assets::vscode_ext_version());
        return join2(&root, &name, self.is_windows);
    }

    fn zed_settings_path(self: &Self) String {
        if self.is_windows && self.app_data.len() != 0 {
            return join3(&self.app_data, "Zed", "settings.json", true);
        }
        return join3(&self.xdg_config, "zed", "settings.json", self.is_windows);
    }

    fn zed_dev_ext_dir(self: &Self) String {
        if self.is_windows && self.local_app_data.len() != 0 {
            return join3(&self.local_app_data, "super-c", "zed-extension", true);
        }
        if self.is_macos {
            let lib = join3(&self.home, "Library", "Application Support", false);
            return join3(&lib, "super-c", "zed-extension", false);
        }
        return join3(&self.xdg_data, "super-c", "zed-extension", false);
    }

    fn editor_cli_path(self: &Self, ed: Editor) String {
        switch ed {
            Editor::Neovim => {
                return find_on_path(&self.path_env, "nvim", self.is_windows);
            },
            Editor::Helix => {
                return find_on_path(&self.path_env, "hx", self.is_windows);
            },
            Editor::Emacs => {
                return find_on_path(&self.path_env, "emacs", self.is_windows);
            },
            Editor::Kate => {
                return find_on_path(&self.path_env, "kate", self.is_windows);
            },
            Editor::VSCode => {
                let p1 = find_on_path(&self.path_env, "code", self.is_windows);
                if p1.len() != 0 {
                    return p1;
                }
                let p2 = find_on_path(&self.path_env, "code-insiders", self.is_windows);
                if p2.len() != 0 {
                    return p2;
                }
                let p3 = find_on_path(&self.path_env, "codium", self.is_windows);
                if p3.len() != 0 {
                    return p3;
                }
                if self.is_macos && !self.skip_system_apps {
                    let app = "/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code";
                    if path_exists(app) {
                        return String::from_str(app);
                    }
                    let uapp = join2(
                        &self.home,
                        "Applications/Visual Studio Code.app/Contents/Resources/app/bin/code",
                        false,
                    );
                    if path_exists(&uapp) {
                        return uapp;
                    }
                }
                if self.is_windows && !self.skip_system_apps && self.local_app_data.len() != 0 {
                    let w = join3(&self.local_app_data, "Programs", "Microsoft VS Code/bin/code.cmd", true);
                    if path_exists(&w) {
                        return w;
                    }
                }
                return String::new();
            },
            Editor::Cursor => {
                let p1 = find_on_path(&self.path_env, "cursor", self.is_windows);
                if p1.len() != 0 {
                    return p1;
                }
                if self.is_macos && !self.skip_system_apps {
                    let app = "/Applications/Cursor.app/Contents/Resources/app/bin/cursor";
                    if path_exists(app) {
                        return String::from_str(app);
                    }
                    let uapp = join2(&self.home, "Applications/Cursor.app/Contents/Resources/app/bin/cursor", false);
                    if path_exists(&uapp) {
                        return uapp;
                    }
                }
                if self.is_windows && !self.skip_system_apps && self.local_app_data.len() != 0 {
                    let w = join3(&self.local_app_data, "Programs", "cursor/resources/app/bin/cursor.cmd", true);
                    if path_exists(&w) {
                        return w;
                    }
                }
                return String::new();
            },
            Editor::Windsurf => {
                let p1 = find_on_path(&self.path_env, "windsurf", self.is_windows);
                if p1.len() != 0 {
                    return p1;
                }
                if self.is_macos && !self.skip_system_apps {
                    let app = "/Applications/Windsurf.app/Contents/Resources/app/bin/windsurf";
                    if path_exists(app) {
                        return String::from_str(app);
                    }
                    let uapp = join2(&self.home, "Applications/Windsurf.app/Contents/Resources/app/bin/windsurf", false);
                    if path_exists(&uapp) {
                        return uapp;
                    }
                }
                if self.is_windows && !self.skip_system_apps && self.local_app_data.len() != 0 {
                    let w = join3(&self.local_app_data, "Programs", "windsurf/bin/windsurf.cmd", true);
                    if path_exists(&w) {
                        return w;
                    }
                }
                return String::new();
            },
            Editor::Zed => {
                let p1 = find_on_path(&self.path_env, "zed", self.is_windows);
                if p1.len() != 0 {
                    return p1;
                }
                let p2 = find_on_path(&self.path_env, "zeditor", self.is_windows);
                if p2.len() != 0 {
                    return p2;
                }
                if self.is_macos && !self.skip_system_apps {
                    let app = "/Applications/Zed.app/Contents/MacOS/cli";
                    if path_exists(app) {
                        return String::from_str(app);
                    }
                }
                return String::new();
            },
        }
    }

    fn editor_present(self: &Self, ed: Editor, cli_path: str) bool {
        if cli_path.len() != 0 {
            return true;
        }
        switch ed {
            Editor::Neovim => {
                return path_exists(self.nvim_config_dir().as_str());
            },
            Editor::Helix => {
                return path_exists(self.helix_config_dir().as_str());
            },
            Editor::Emacs => {
                return path_exists(self.emacs_config_dir().as_str()) || self.is_macos && !self.skip_system_apps && path_exists(
                    "/Applications/Emacs.app",
                );
            },
            Editor::Kate => {
                let p = self.kate_lsp_settings_path();
                let kdir = parent_dir(parent_dir(&p));
                return path_exists(kdir) || self.is_macos && !self.skip_system_apps && path_exists(
                    "/Applications/kate.app",
                );
            },
            Editor::VSCode => {
                return path_exists(self.vscode_family_ext_root(Editor::VSCode).as_str()) || self.is_macos && !self.skip_system_apps && path_exists(
                    "/Applications/Visual Studio Code.app",
                );
            },
            Editor::Cursor => {
                return path_exists(self.vscode_family_ext_root(Editor::Cursor).as_str()) || self.is_macos && !self.skip_system_apps && path_exists(
                    "/Applications/Cursor.app",
                );
            },
            Editor::Windsurf => {
                return path_exists(self.vscode_family_ext_root(Editor::Windsurf).as_str()) || self.is_macos && !self.skip_system_apps && path_exists(
                    "/Applications/Windsurf.app",
                );
            },
            Editor::Zed => {
                let zp = self.zed_settings_path();
                return path_exists(parent_dir(&zp)) || self.is_macos && !self.skip_system_apps && path_exists(
                    "/Applications/Zed.app",
                );
            },
        }
    }

    fn is_already_installed(self: &Self, ed: Editor) bool {
        switch ed {
            Editor::Neovim => {
                return path_exists(self.nvim_plugin_path().as_str());
            },
            Editor::Helix => {
                let p = self.helix_languages_path();
                if let Some(txt) = read_text_file(&p) {
                    return contains_str(&txt, HELIX_BEGIN) || contains_str(&txt, "[language-server.super-c]");
                }
                return false;
            },
            Editor::Emacs => {
                let dir = self.emacs_config_dir();
                let el = join2(&dir, "super-c-lsp.el", self.is_windows);
                return path_exists(&el);
            },
            Editor::Kate => {
                let p = self.kate_lsp_settings_path();
                if let Some(txt) = read_text_file(&p) {
                    return contains_str(&txt, "\"super-c\"");
                }
                return false;
            },
            Editor::VSCode | Editor::Cursor | Editor::Windsurf => {
                if path_exists(self.vscode_family_ext_dir(ed).as_str()) {
                    return true;
                }
                // Also recognize legacy symlink name (`super-c-0.1.0`) created by `editors/vscode/install.sh`.
                let root = self.vscode_family_ext_root(ed);
                let legacy = join2(&root, format("super-c-{}", assets::vscode_ext_version()).as_str(), self.is_windows);
                return path_exists(&legacy);
            },
            Editor::Zed => {
                let dir = self.zed_dev_ext_dir();
                let toml = join2(&dir, "extension.toml", self.is_windows);
                return path_exists(&toml);
            },
        }
    }

    fn target_summary(self: &Self, ed: Editor) String {
        switch ed {
            Editor::Neovim => {
                return shorten_home(self.nvim_plugin_path().as_str(), &self.home);
            },
            Editor::Helix => {
                return shorten_home(self.helix_languages_path().as_str(), &self.home);
            },
            Editor::Emacs => {
                let dir = self.emacs_config_dir();
                let el = join2(&dir, "super-c-lsp.el", self.is_windows);
                return shorten_home(&el, &self.home);
            },
            Editor::Kate => {
                return shorten_home(self.kate_lsp_settings_path().as_str(), &self.home);
            },
            Editor::VSCode | Editor::Cursor | Editor::Windsurf => {
                return String::from_str("bundled .vsix extension");
            },
            Editor::Zed => {
                return shorten_home(self.zed_dev_ext_dir().as_str(), &self.home);
            },
        }
    }
}

/// Scan the environment for all installed editors.
pub(package) fn detect_installed(e: &InstallEnv) Vector<FoundEditor> {
    let mut found = Vector::<FoundEditor>::new();
    let vis_base = path_basename_lower(&e.visual_editor);
    let all = all_editors();
    for i in 0..EDITOR_COUNT {
        let ed = all[i];
        let cli = e.editor_cli_path(ed);
        if e.editor_present(ed, &cli) {
            let is_def = match_visual_editor(ed, &vis_base);
            found.push(
                FoundEditor {
                    editor: ed,
                    already_installed: e.is_already_installed(ed),
                    cli_path: cli,
                    target_summary: e.target_summary(ed),
                    is_default_editor: is_def,
                },
            );
        }
    }
    return found;
}

const fn match_visual_editor(ed: Editor, base: str) bool {
    if base.len() == 0 {
        return false;
    }
    return switch ed {
        Editor::Neovim => base == "nvim" || base == "nvim.exe",
        Editor::Helix => base == "hx" || base == "hx.exe",
        Editor::Emacs => base == "emacs" || base == "emacsclient",
        Editor::Kate => base == "kate" || base == "kate.exe",
        Editor::VSCode => base == "code" || base == "code-insiders" || base == "codium",
        Editor::Cursor => base == "cursor",
        Editor::Windsurf => base == "windsurf",
        Editor::Zed => base == "zed" || base == "zeditor",
    };
}

// ============================================================================
// Per-editor install & uninstall implementations
// ============================================================================

const HELIX_BEGIN: str = "# >>> super-c lsp >>>";
const HELIX_END: str = "# <<< super-c lsp <<<";
const EMACS_BEGIN: str = ";;; >>> super-c lsp >>>";
const EMACS_END: str = ";;; <<< super-c lsp <<<";

/// Install Super-C LSP support for a single editor.
pub(package) fn install_editor(e: &InstallEnv, ed: Editor) InstallOutcome {
    return switch ed {
        Editor::Neovim => install_neovim(e),
        Editor::Helix => install_helix(e),
        Editor::Emacs => install_emacs(e),
        Editor::Kate => install_kate(e),
        Editor::VSCode | Editor::Cursor | Editor::Windsurf => install_vscode_family(e, ed),
        Editor::Zed => install_zed(e),
    };
}

/// Remove Super-C LSP support for a single editor.
pub(package) fn uninstall_editor(e: &InstallEnv, ed: Editor) InstallOutcome {
    return switch ed {
        Editor::Neovim => uninstall_neovim(e),
        Editor::Helix => uninstall_helix(e),
        Editor::Emacs => uninstall_emacs(e),
        Editor::Kate => uninstall_kate(e),
        Editor::VSCode | Editor::Cursor | Editor::Windsurf => uninstall_vscode_family(e, ed),
        Editor::Zed => uninstall_zed(e),
    };
}

fn neovim_plugin_lua(server_cmd: str) String {
    let esc = escape_dq(server_cmd);
    let mut out = String::with_capacity(1024);
    out.push_str("-- Managed by `super-c lsp`. Remove with `super-c lsp uninstall --editor=neovim`.\n");
    out.push_str("vim.filetype.add({\n");
    out.push_str("  extension = {\n");
    out.push_str("    spc = \"super_c\",\n");
    out.push_str("    lir = \"super_c_lir\",\n");
    out.push_str("  },\n");
    out.push_str("  filename = {\n");
    out.push_str("    [\"build.toml\"] = \"superc_manifest\",\n");
    out.push_str("  },\n");
    out.push_str("})\n\n");
    out.push_str("local cmd = { \"");
    out.push_str(&esc);
    out.push_str("\", \"lsp\" }\n");
    out.push_str("local filetypes = { \"super_c\", \"super_c_lir\", \"superc_manifest\" }\n");
    out.push_str("local root_markers = { \"build.toml\", \".git\" }\n\n");
    out.push_str("if vim.lsp and vim.lsp.config and vim.lsp.enable then\n");
    out.push_str("  vim.lsp.config(\"super_c\", {\n");
    out.push_str("    cmd = cmd,\n");
    out.push_str("    filetypes = filetypes,\n");
    out.push_str("    root_markers = root_markers,\n");
    out.push_str("  })\n");
    out.push_str("  vim.lsp.enable(\"super_c\")\n");
    out.push_str("elseif vim.lsp and vim.lsp.start then\n");
    out.push_str("  vim.api.nvim_create_autocmd(\"FileType\", {\n");
    out.push_str("    group = vim.api.nvim_create_augroup(\"SuperCLsp\", { clear = true }),\n");
    out.push_str("    pattern = filetypes,\n");
    out.push_str("    callback = function(args)\n");
    out.push_str("      local root = vim.fs.root and vim.fs.root(args.buf, root_markers)\n");
    out.push_str(
        "        or vim.fs.dirname(vim.fs.find(root_markers, { upward = true, path = args.file })[1] or args.file)\n",
    );
    out.push_str("      vim.lsp.start({ name = \"super_c\", cmd = cmd, root_dir = root })\n");
    out.push_str("    end,\n");
    out.push_str("  })\n");
    out.push_str("end\n");
    return out;
}

fn install_neovim(e: &InstallEnv) InstallOutcome {
    let path = e.nvim_plugin_path();
    let body = neovim_plugin_lua(&e.server_cmd);
    if e.dry_run {
        return InstallOutcome { editor: Neovim, ok: true, message: format("[dry-run] would write {}", path.as_str()) };
    }
    if !write_file_with_dirs(&path, &body) {
        return InstallOutcome { editor: Neovim, ok: false, message: format("failed to write {}", path.as_str()) };
    }
    return InstallOutcome { editor: Neovim, ok: true, message: format("wrote {}", path.as_str()) };
}

fn uninstall_neovim(e: &InstallEnv) InstallOutcome {
    let path = e.nvim_plugin_path();
    if !path_exists(&path) {
        return InstallOutcome { editor: Neovim, ok: true, message: String::from_str("not installed") };
    }
    if e.dry_run {
        return InstallOutcome { editor: Neovim, ok: true, message: format("[dry-run] would remove {}", path.as_str()) };
    }
    let _ = fs::unlink(&path);
    return InstallOutcome { editor: Neovim, ok: true, message: format("removed {}", path.as_str()) };
}

fn helix_block(server_cmd: str) String {
    let esc = escape_dq(server_cmd);
    let mut out = String::with_capacity(512);
    out.push_str(HELIX_BEGIN);
    out.push_str("\n[language-server.super-c]\ncommand = \"");
    out.push_str(&esc);
    out.push_str(
        "\"\nargs = [\"lsp\"]\n\n[[language]]\nname = \"super-c\"\nscope = \"source.super-c\"\nfile-types = [\"spc\"]\nroots = [\"build.toml\"]\ncomment-token = \"//\"\nindent = { tab-width = 4, unit = \"    \" }\nlanguage-servers = [\"super-c\"]\n\n[[language]]\nname = \"super-c-lir\"\nscope = \"source.super-c-lir\"\nfile-types = [\"lir\"]\nroots = [\"build.toml\"]\ncomment-token = \";\"\nlanguage-servers = [\"super-c\"]\n",
    );
    out.push_str(HELIX_END);
    out.push_str("\n");
    return out;
}

fn install_helix(e: &InstallEnv) InstallOutcome {
    let path = e.helix_languages_path();
    let existing = read_text_file(&path).unwrap_or(String::new());
    if !contains_str(&existing, HELIX_BEGIN) && contains_str(&existing, "[language-server.super-c]") {
        return InstallOutcome {
            editor: Helix,
            ok: true,
            message: format("already configured in {} (user-managed)", path.as_str()),
        };
    }
    let blk = helix_block(&e.server_cmd);
    let updated = upsert_marked_block(&existing, HELIX_BEGIN, HELIX_END, &blk);
    if e.dry_run {
        return InstallOutcome { editor: Helix, ok: true, message: format("[dry-run] would update {}", path.as_str()) };
    }
    if !write_file_with_dirs(&path, &updated) {
        return InstallOutcome { editor: Helix, ok: false, message: format("failed to write {}", path.as_str()) };
    }
    return InstallOutcome { editor: Helix, ok: true, message: format("updated {}", path.as_str()) };
}

fn uninstall_helix(e: &InstallEnv) InstallOutcome {
    let path = e.helix_languages_path();
    let existing = switch read_text_file(&path) {
        Some(s) => s,
        None => {
            return InstallOutcome { editor: Helix, ok: true, message: String::from_str("not installed") };
        },
    };
    let (changed, updated) = remove_marked_block(&existing, HELIX_BEGIN, HELIX_END);
    if !changed {
        return InstallOutcome { editor: Helix, ok: true, message: String::from_str("no managed block found") };
    }
    if e.dry_run {
        return InstallOutcome { editor: Helix, ok: true, message: format("[dry-run] would update {}", path.as_str()) };
    }
    if !write_file_with_dirs(&path, &updated) {
        return InstallOutcome { editor: Helix, ok: false, message: format("failed to write {}", path.as_str()) };
    }
    return InstallOutcome { editor: Helix, ok: true, message: format("removed managed block from {}", path.as_str()) };
}

fn emacs_lsp_el(server_cmd: str) String {
    let esc = escape_dq(server_cmd);
    let mut out = String::with_capacity(768);
    out.push_str(";;; super-c-lsp.el --- Super-C Eglot integration (managed by `super-c lsp`)\n\n");
    out.push_str("(define-derived-mode super-c-mode prog-mode \"Super-C\"\n");
    out.push_str("  \"Major mode for Super-C source files.\"\n");
    out.push_str("  (setq-local comment-start \"// \")\n");
    out.push_str("  (setq-local comment-end \"\"))\n\n");
    out.push_str("(add-to-list 'auto-mode-alist '(\"\\\\.spc\\\\'\" . super-c-mode))\n");
    out.push_str("(add-to-list 'auto-mode-alist '(\"\\\\.lir\\\\'\" . super-c-mode))\n\n");
    out.push_str("(with-eval-after-load 'eglot\n");
    out.push_str("  (add-to-list 'eglot-server-programs\n");
    out.push_str("               '(super-c-mode \"");
    out.push_str(&esc);
    out.push_str("\" \"lsp\")))\n\n");
    out.push_str("(when (fboundp 'eglot-ensure)\n");
    out.push_str("  (add-hook 'super-c-mode-hook #'eglot-ensure))\n\n");
    out.push_str("(provide 'super-c-lsp)\n");
    return out;
}

fn emacs_init_block(el_path: str) String {
    let esc = escape_dq(el_path);
    let mut out = String::with_capacity(192);
    out.push_str(EMACS_BEGIN);
    out.push_str("\n(when (file-exists-p \"");
    out.push_str(&esc);
    out.push_str("\")\n  (load \"");
    out.push_str(&esc);
    out.push_str("\" nil 'nomessage))\n");
    out.push_str(EMACS_END);
    out.push_str("\n");
    return out;
}

fn install_emacs(e: &InstallEnv) InstallOutcome {
    let dir = e.emacs_config_dir();
    let el_path = join2(&dir, "super-c-lsp.el", e.is_windows);
    let init_path = join2(&dir, "init.el", e.is_windows);
    let el_body = emacs_lsp_el(&e.server_cmd);
    let existing_init = read_text_file(&init_path).unwrap_or(String::new());
    let init_blk = emacs_init_block(&el_path);
    let updated_init = upsert_marked_block(&existing_init, EMACS_BEGIN, EMACS_END, &init_blk);
    if e.dry_run {
        return InstallOutcome {
            editor: Emacs,
            ok: true,
            message: format("[dry-run] would write {} and update {}", el_path.as_str(), init_path.as_str()),
        };
    }
    if !write_file_with_dirs(&el_path, &el_body) {
        return InstallOutcome { editor: Emacs, ok: false, message: format("failed to write {}", el_path.as_str()) };
    }
    if !write_file_with_dirs(&init_path, &updated_init) {
        return InstallOutcome { editor: Emacs, ok: false, message: format("failed to update {}", init_path.as_str()) };
    }
    return InstallOutcome {
        editor: Emacs,
        ok: true,
        message: format("wrote {} and updated {}", el_path.as_str(), init_path.as_str()),
    };
}

fn uninstall_emacs(e: &InstallEnv) InstallOutcome {
    let dir = e.emacs_config_dir();
    let el_path = join2(&dir, "super-c-lsp.el", e.is_windows);
    let init_path = join2(&dir, "init.el", e.is_windows);
    let had_el = path_exists(&el_path);
    let existing_init = read_text_file(&init_path).unwrap_or(String::new());
    let (changed, updated_init) = remove_marked_block(&existing_init, EMACS_BEGIN, EMACS_END);
    if !had_el && !changed {
        return InstallOutcome { editor: Emacs, ok: true, message: String::from_str("not installed") };
    }
    if e.dry_run {
        return InstallOutcome {
            editor: Emacs,
            ok: true,
            message: format("[dry-run] would remove {} and update {}", el_path.as_str(), init_path.as_str()),
        };
    }
    if had_el {
        let _ = fs::unlink(&el_path);
    }
    if changed {
        let _ = write_file_with_dirs(&init_path, &updated_init);
    }
    return InstallOutcome { editor: Emacs, ok: true, message: format("removed {}", el_path.as_str()) };
}

const fn kate_syntax_xml() str<'static> {
    return M"(<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE language>
<language name="Super-C" version="1" kateversion="5.0" section="Sources" extensions="*.spc;*.lir" mimetype="text/x-super-c" author="Super-C" license="MIT">
  <highlighting>
    <list name="keywords">
      <item>fn</item><item>pub</item><item>let</item><item>mut</item><item>const</item><item>static</item>
      <item>struct</item><item>enum</item><item>union</item><item>interface</item><item>extend</item><item>type</item>
      <item>import</item><item>as</item><item>if</item><item>else</item><item>switch</item><item>for</item>
      <item>in</item><item>while</item><item>loop</item><item>break</item><item>continue</item><item>return</item>
      <item>unsafe</item><item>extern</item><item>launch</item><item>requires</item><item>ensures</item>
      <item>true</item><item>false</item><item>null</item><item>self</item><item>Self</item>
    </list>
    <contexts>
      <context attribute="Normal Text" lineEndContext="#stay" name="Normal">
        <keyword attribute="Keyword" context="#stay" String="keywords"/>
        <Detect2Chars attribute="Comment" context="LineComment" char="/" char1="/"/>
        <Detect2Chars attribute="Comment" context="BlockComment" char="/" char1="*"/>
        <DetectChar attribute="String" context="String" char="&quot;"/>
      </context>
      <context attribute="Comment" lineEndContext="#pop" name="LineComment"/>
      <context attribute="Comment" lineEndContext="#stay" name="BlockComment">
        <Detect2Chars attribute="Comment" context="#pop" char="*" char1="/"/>
      </context>
      <context attribute="String" lineEndContext="#pop" name="String">
        <HlCStringChar attribute="String" context="#stay"/>
        <DetectChar attribute="String" context="#pop" char="&quot;"/>
      </context>
    </contexts>
    <itemDatas>
      <itemData name="Normal Text" defStyleNum="dsNormal"/>
      <itemData name="Keyword" defStyleNum="dsKeyword"/>
      <itemData name="Comment" defStyleNum="dsComment"/>
      <itemData name="String" defStyleNum="dsString"/>
    </itemDatas>
  </highlighting>
  <general>
    <comments>
      <comment name="singleLine" start="//"/>
      <comment name="multiLine" start="/*" end="*/"/>
    </comments>
  </general>
</language>
)";
}

fn strip_jsonc(src: str) String {
    let n = src.len();
    let mut no_comments = String::with_capacity(n);
    let mut i: usize = 0;
    let mut in_str = false;
    while i < n {
        let c = src.byte_at(i);
        if in_str {
            no_comments.push_byte(c);
            if c == b'\\' && i + 1 < n {
                i += 1;
                no_comments.push_byte(src.byte_at(i));
            } else if c == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if c == b'"' {
            in_str = true;
            no_comments.push_byte(c);
            i += 1;
            continue;
        }
        if c == b'/' && i + 1 < n && src.byte_at(i + 1) == b'/' {
            i += 2;
            while i < n && src.byte_at(i) != b'\n' {
                i += 1;
            }
            continue;
        }
        if c == b'/' && i + 1 < n && src.byte_at(i + 1) == b'*' {
            i += 2;
            while i + 1 < n && !(src.byte_at(i) == b'*' && src.byte_at(i + 1) == b'/') {
                i += 1;
            }
            if i + 1 < n {
                i += 2;
            } else {
                i = n;
            }
            continue;
        }
        no_comments.push_byte(c);
        i += 1;
    }

    // Strip trailing commas immediately preceding `}` or `]` outside strings.
    let m = no_comments.len();
    let mut out = String::with_capacity(m);
    let mut k: usize = 0;
    in_str = false;
    while k < m {
        let c = no_comments.as_str().byte_at(k);
        if in_str {
            out.push_byte(c);
            if c == b'\\' && k + 1 < m {
                k += 1;
                out.push_byte(no_comments.as_str().byte_at(k));
            } else if c == b'"' {
                in_str = false;
            }
            k += 1;
            continue;
        }
        if c == b'"' {
            in_str = true;
            out.push_byte(c);
            k += 1;
            continue;
        }
        if c == b',' {
            let mut look = k + 1;
            while look < m && is_ws(no_comments.as_str().byte_at(look)) {
                look += 1;
            }
            if look < m && (no_comments.as_str().byte_at(look) == b'}' || no_comments.as_str().byte_at(look) == b']') {
                k += 1;
                continue;
            }
        }
        out.push_byte(c);
        k += 1;
    }
    return out;
}

fn parse_jsonc(src: str) Result<j::JSON, String> {
    let clean = strip_jsonc(src);
    return j::parse(&clean);
}

const fn json_obj_get_mut<'a>(v: &'a mut j::JSON, key: str) Option<&'a mut j::JSON> {
    if let Obj(pairs) = v {
        for i in 0..pairs.len() {
            if pairs[i].key.as_str() == key {
                return Some(&mut pairs[i].value);
            }
        }
    }
    return None;
}

fn json_obj_remove(v: &mut j::JSON, key: str) bool {
    if let Obj(pairs) = v {
        for i in 0..pairs.len() {
            if pairs[i].key.as_str() == key {
                for k in i + 1..pairs.len() {
                    let next = pairs[k].clone();
                    pairs[k - 1] = next;
                }
                let _ = pairs.pop();
                return true;
            }
        }
    }
    return false;
}

fn push_indent(out: &mut String, level: usize) {
    for _ in 0..level * 2 {
        out.push_byte(b' ');
    }
}

fn dump_json_pretty(v: &j::JSON, level: usize, out: &mut String) {
    switch v {
        Arr(items) => {
            if items.len() == 0 {
                out.push_str("[]");
                return;
            }
            let mut all_scalar = true;
            for i in 0..items.len() {
                if items[i].is_array() || items[i].is_object() {
                    all_scalar = false;
                    break;
                }
            }
            if all_scalar {
                out.push_byte(b'[');
                for i in 0..items.len() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let s = items[i].dump();
                    out.push_str(&s);
                }
                out.push_byte(b']');
                return;
            }
            out.push_str("[\n");
            for i in 0..items.len() {
                if i > 0 {
                    out.push_str(",\n");
                }
                push_indent(out, level + 1);
                dump_json_pretty(&items[i], level + 1, out);
            }
            out.push_byte(b'\n');
            push_indent(out, level);
            out.push_byte(b']');
        },
        Obj(pairs) => {
            if pairs.len() == 0 {
                out.push_str("{}");
                return;
            }
            out.push_str("{\n");
            for i in 0..pairs.len() {
                if i > 0 {
                    out.push_str(",\n");
                }
                push_indent(out, level + 1);
                let ks = j::JSON::str(&pairs[i].key).dump();
                out.push_str(&ks);
                out.push_str(": ");
                dump_json_pretty(&pairs[i].value, level + 1, out);
            }
            out.push_byte(b'\n');
            push_indent(out, level);
            out.push_byte(b'}');
        },
        _ => {
            let s = v.dump();
            out.push_str(&s);
        },
    }
}

fn to_pretty_json(v: &j::JSON) String {
    let mut out = String::with_capacity(256);
    dump_json_pretty(v, 0, &mut out);
    out.push_byte(b'\n');
    return out;
}

pub(package) fn upsert_kate_json(existing: str, server_cmd: str) Result<String, String> {
    let mut root = if trim_ascii(existing).len() == 0 {
        j::JSON::object()
    } else {
        switch parse_jsonc(existing) {
            Ok(v) => v,
            Err(_) => {
                return Err(String::from_str("could not parse existing Kate settings.json"));
            },
        }
    };
    if !root.is_object() {
        return Err(String::from_str("existing Kate settings.json root is not a JSON object"));
    }
    if !root.contains_key("servers") {
        root.emplace("servers", j::JSON::object());
    }
    let mut entry = j::JSON::object();
    let mut cmd = j::JSON::array();
    cmd.push_back(j::JSON::str(server_cmd));
    cmd.push_back(j::JSON::str("lsp"));
    entry.emplace("command", cmd);
    let mut roots = j::JSON::array();
    roots.push_back(j::JSON::str("build.toml"));
    entry.emplace("rootIndicationFileNames", roots);
    entry.emplace("highlightingModeRegex", j::JSON::str("^Super-C$"));
    entry.emplace("url", j::JSON::str("https://github.com/AntoineBastide47/super-c"));

    if let Some(sv) = json_obj_get_mut(&mut root, "servers") {
        if !sv.is_object() {
            return Err(String::from_str("Kate settings.json `servers` field is not an object"));
        }
        sv.emplace("super-c", entry);
    }
    return Ok(to_pretty_json(&root));
}

pub(package) fn remove_kate_json(existing: str) Result<(bool, String), String> {
    if trim_ascii(existing).len() == 0 {
        return Ok((false, String::new()));
    }
    let mut root = switch parse_jsonc(existing) {
        Ok(v) => v,
        Err(_) => {
            return Err(String::from_str("could not parse existing Kate settings.json"));
        },
    };
    let mut removed = false;
    if let Some(sv) = json_obj_get_mut(&mut root, "servers") {
        if json_obj_remove(sv, "super-c") {
            removed = true;
        }
    }
    if !removed {
        return Ok((false, String::from_str(existing)));
    }
    return Ok((true, to_pretty_json(&root)));
}

fn install_kate(e: &InstallEnv) InstallOutcome {
    let settings_path = e.kate_lsp_settings_path();
    let syntax_path = e.kate_syntax_path();
    let existing = read_text_file(&settings_path).unwrap_or(String::new());
    let updated = switch upsert_kate_json(&existing, &e.server_cmd) {
        Ok(s) => s,
        Err(msg) => {
            return InstallOutcome { editor: Kate, ok: false, message: msg };
        },
    };
    if e.dry_run {
        return InstallOutcome {
            editor: Kate,
            ok: true,
            message: format("[dry-run] would write {} and update {}", syntax_path.as_str(), settings_path.as_str()),
        };
    }
    if !write_file_with_dirs(&syntax_path, kate_syntax_xml()) {
        return InstallOutcome { editor: Kate, ok: false, message: format("failed to write {}", syntax_path.as_str()) };
    }
    if !write_file_with_dirs(&settings_path, &updated) {
        return InstallOutcome { editor: Kate, ok: false, message: format("failed to write {}", settings_path.as_str()) };
    }
    return InstallOutcome {
        editor: Kate,
        ok: true,
        message: format("updated {} and wrote {}", settings_path.as_str(), syntax_path.as_str()),
    };
}

fn uninstall_kate(e: &InstallEnv) InstallOutcome {
    let settings_path = e.kate_lsp_settings_path();
    let syntax_path = e.kate_syntax_path();
    let had_xml = path_exists(&syntax_path);
    let existing = read_text_file(&settings_path).unwrap_or(String::new());
    let (changed, updated) = switch remove_kate_json(&existing) {
        Ok(r) => r,
        Err(msg) => {
            return InstallOutcome { editor: Kate, ok: false, message: msg };
        },
    };
    if !had_xml && !changed {
        return InstallOutcome { editor: Kate, ok: true, message: String::from_str("not installed") };
    }
    if e.dry_run {
        return InstallOutcome {
            editor: Kate,
            ok: true,
            message: format("[dry-run] would remove {} and update {}", syntax_path.as_str(), settings_path.as_str()),
        };
    }
    if had_xml {
        let _ = fs::unlink(&syntax_path);
    }
    if changed {
        let _ = write_file_with_dirs(&settings_path, &updated);
    }
    return InstallOutcome { editor: Kate, ok: true, message: format("removed Kate LSP configuration") };
}

fn install_vscode_family(e: &InstallEnv, ed: Editor) InstallOutcome {
    let cli = e.editor_cli_path(ed);
    let ext_dir = e.vscode_family_ext_dir(ed);
    if e.dry_run {
        if cli.len() != 0 && !e.skip_cli_spawn {
            return InstallOutcome {
                editor: ed,
                ok: true,
                message: format("[dry-run] would run `{} --install-extension <bundled.vsix>`", cli.as_str()),
            };
        }
        return InstallOutcome {
            editor: ed,
            ok: true,
            message: format("[dry-run] would extract bundled extension into {}", ext_dir.as_str()),
        };
    }

    let vsix = switch decode_base64(assets::vscode_vsix_b64()) {
        Ok(b) => b,
        Err(msg) => {
            return InstallOutcome { editor: ed, ok: false, message: msg };
        },
    };

    if cli.len() != 0 && !e.skip_cli_spawn {
        let tmp_base = switch fs::temp_dir() {
            Ok(d) => d,
            Err(_) => String::from_str("/tmp"),
        };
        let pid = switch process::pid() {
            Ok(p) => p,
            Err(_) => 0u32,
        };
        let vsix_path = join2(&tmp_base, format("super-c-lsp-{}.vsix", pid).as_str(), e.is_windows);
        if write_bytes_with_dirs(&vsix_path, &vsix) {
            let args: [str; 4] = [cli.as_str(), "--install-extension", vsix_path.as_str(), "--force"];
            let rc = run_quiet_command(&args[0..4]);
            let _ = fs::unlink(&vsix_path);
            if rc == 0 {
                return InstallOutcome {
                    editor: ed,
                    ok: true,
                    message: format("installed {} via {}", assets::vscode_ext_id(), cli.as_str()),
                };
            }
        }
    }

    // Direct unpack fallback when the editor CLI shim is unavailable or failed.
    switch extract_vsix_extension(&vsix, &ext_dir, e.is_windows) {
        Ok(_) => {
            return InstallOutcome {
                editor: ed,
                ok: true,
                message: format("extracted bundled extension to {}", ext_dir.as_str()),
            };
        },
        Err(msg) => {
            return InstallOutcome { editor: ed, ok: false, message: msg };
        },
    }
}

fn uninstall_vscode_family(e: &InstallEnv, ed: Editor) InstallOutcome {
    let cli = e.editor_cli_path(ed);
    let ext_dir = e.vscode_family_ext_dir(ed);
    if e.dry_run {
        return InstallOutcome {
            editor: ed,
            ok: true,
            message: format("[dry-run] would uninstall {}", assets::vscode_ext_id()),
        };
    }
    let mut removed = false;
    if cli.len() != 0 && !e.skip_cli_spawn {
        let args: [str; 3] = [cli.as_str(), "--uninstall-extension", assets::vscode_ext_id()];
        if run_quiet_command(&args[0..3]) == 0 {
            removed = true;
        }
    }
    if path_exists(&ext_dir) {
        let _ = fs::remove_all(&ext_dir);
        removed = true;
    }
    if !removed {
        return InstallOutcome { editor: ed, ok: true, message: String::from_str("not installed") };
    }
    return InstallOutcome { editor: ed, ok: true, message: format("uninstalled {}", assets::vscode_ext_id()) };
}

pub(package) fn upsert_zed_settings_json(existing: str, server_cmd: str) Result<String, String> {
    let mut root = if trim_ascii(existing).len() == 0 {
        j::JSON::object()
    } else {
        switch parse_jsonc(existing) {
            Ok(v) => v,
            Err(_) => {
                return Err(String::from_str("could not parse existing Zed settings.json"));
            },
        }
    };
    if !root.is_object() {
        return Err(String::from_str("existing Zed settings.json root is not a JSON object"));
    }
    if !root.contains_key("lsp") {
        root.emplace("lsp", j::JSON::object());
    }
    let mut bin = j::JSON::object();
    bin.emplace("path", j::JSON::str(server_cmd));
    let mut args = j::JSON::array();
    args.push_back(j::JSON::str("lsp"));
    bin.emplace("arguments", args);
    let mut sc = j::JSON::object();
    sc.emplace("binary", bin);
    if let Some(lsp_obj) = json_obj_get_mut(&mut root, "lsp") {
        if !lsp_obj.is_object() {
            return Err(String::from_str("Zed settings.json `lsp` field is not an object"));
        }
        lsp_obj.emplace("super-c", sc);
    }
    return Ok(to_pretty_json(&root));
}

pub(package) fn remove_zed_settings_json(existing: str) Result<(bool, String), String> {
    if trim_ascii(existing).len() == 0 {
        return Ok((false, String::new()));
    }
    let mut root = switch parse_jsonc(existing) {
        Ok(v) => v,
        Err(_) => {
            return Err(String::from_str("could not parse existing Zed settings.json"));
        },
    };
    let mut removed = false;
    if let Some(lsp_obj) = json_obj_get_mut(&mut root, "lsp") {
        if json_obj_remove(lsp_obj, "super-c") {
            removed = true;
        }
    }
    if !removed {
        return Ok((false, String::from_str(existing)));
    }
    return Ok((true, to_pretty_json(&root)));
}

fn install_zed(e: &InstallEnv) InstallOutcome {
    let dir = e.zed_dev_ext_dir();
    let settings_path = e.zed_settings_path();
    let pin_binary = e.server_cmd.as_str() != "super-c";

    if e.dry_run {
        return InstallOutcome {
            editor: Zed,
            ok: true,
            message: format("[dry-run] would write Zed extension to {}", dir.as_str()),
        };
    }

    let f1 = join2(&dir, "extension.toml", e.is_windows);
    let f2 = join2(&dir, "Cargo.toml", e.is_windows);
    let f3 = join3(&dir, "src", "lib.rs", e.is_windows);
    let f4 = join3(&dir, "languages/super-c", "config.toml", e.is_windows);
    let f5 = join3(&dir, "languages/super-c-lir", "config.toml", e.is_windows);

    if !write_file_with_dirs(&f1, assets::zed_extension_toml()) || !write_file_with_dirs(&f2, assets::zed_cargo_toml()) || !write_file_with_dirs(
        &f3,
        assets::zed_lib_rs(),
    ) || !write_file_with_dirs(&f4, assets::zed_lang_spc_toml()) || !write_file_with_dirs(
        &f5,
        assets::zed_lang_lir_toml(),
    ) {
        return InstallOutcome {
            editor: Zed,
            ok: false,
            message: format("failed to write Zed extension under {}", dir.as_str()),
        };
    }

    if pin_binary {
        let existing = read_text_file(&settings_path).unwrap_or(String::new());
        if let Ok(updated) = upsert_zed_settings_json(&existing, &e.server_cmd) {
            let _ = write_file_with_dirs(&settings_path, &updated);
        }
    }

    return InstallOutcome {
        editor: Zed,
        ok: true,
        message: format("wrote {} (in Zed run `zed: install dev extension` and select that folder)", dir.as_str()),
    };
}

fn uninstall_zed(e: &InstallEnv) InstallOutcome {
    let dir = e.zed_dev_ext_dir();
    let settings_path = e.zed_settings_path();
    let had_dir = path_exists(&dir);
    let existing = read_text_file(&settings_path).unwrap_or(String::new());
    let (changed, updated) = switch remove_zed_settings_json(&existing) {
        Ok(r) => r,
        Err(_) => (false, String::new()),
    };
    if !had_dir && !changed {
        return InstallOutcome { editor: Zed, ok: true, message: String::from_str("not installed") };
    }
    if e.dry_run {
        return InstallOutcome { editor: Zed, ok: true, message: format("[dry-run] would remove {}", dir.as_str()) };
    }
    if had_dir {
        let _ = fs::remove_all(&dir);
    }
    if changed {
        let _ = write_file_with_dirs(&settings_path, &updated);
    }
    return InstallOutcome { editor: Zed, ok: true, message: format("removed {}", dir.as_str()) };
}

/// Return the editor-specific reload or restart instruction printed after an in-editor install.
pub(package) fn reload_hint(ed: Editor, e: &InstallEnv) String {
    let palette = if e.is_macos {
        "Cmd+Shift+P"
    } else {
        "Ctrl+Shift+P"
    };
    return switch ed {
        VSCode | Cursor | Windsurf => format(
            "Reload {} to activate ({} -> Developer: Reload Window), or restart.",
            editor_name(ed),
            palette,
        ),
        Zed => format(
            "Open the Command Palette ({}), run `zed: install dev extension`, and select {} (no restart needed).",
            palette,
            e.zed_dev_ext_dir().as_str(),
        ),
        Neovim => format(
            "Restart Neovim (or run `:source {}` and `:e` in open .spc buffers) to activate.",
            e.nvim_plugin_path().as_str(),
        ),
        Helix => String::from_str("Run `:config-reload` (and reopen open .spc buffers) or restart Helix to activate."),
        Emacs => {
            let dir = e.emacs_config_dir();
            let el = join2(&dir, "super-c-lsp.el", e.is_windows);
            format(
                "Restart Emacs (or run `M-x load-file RET {} RET` and enable `super-c-mode`) to activate.",
                el.as_str(),
            )
        },
        Kate => String::from_str("Restart Kate to reload syntax highlighting and LSP client settings."),
    };
}

// ============================================================================
// Top-level detect-or-ask driver
// ============================================================================

/// Execute the `super-c lsp` installer workflow (detect active editor, or open checklist TUI).
pub(package) fn run_install_cli(opts: &InstallOpts) i32 {
    if opts.bad_arg.len() != 0 {
        eprintln(
            "error: unknown editor '{}' (supported: neovim, helix, emacs, kate, vscode, cursor, windsurf, zed)",
            opts.bad_arg.as_str(),
        );
        return 1;
    }

    let env_cfg = InstallEnv::from_system(opts.dry_run);
    let active_host = detect_host_editor();
    let mut targets = Vector::<Editor>::new();

    if opts.editors.len() != 0 {
        for i in 0..opts.editors.len() {
            targets.push(opts.editors[i]);
        }
    } else if opts.all {
        let found = detect_installed(&env_cfg);
        if found.len() == 0 {
            println("No supported editors detected. Specify one explicitly with --editor=<name>.");
            return 0;
        }
        for i in 0..found.len() {
            targets.push(found[i].editor);
        }
    } else {
        // Detect-or-ask workflow: check active host editor first unless `--ask` was requested.
        let host: Option<Editor> = if opts.ask {
            None
        } else {
            active_host
        };
        if let Some(ed) = host {
            let verb = if opts.uninstall {
                "Uninstalling"
            } else {
                "Installing"
            };
            println("Detected {} terminal; {} Super-C LSP...", editor_name(ed), verb);
            targets.push(ed);
        } else {
            let found = detect_installed(&env_cfg);
            if found.len() == 0 {
                println("No supported editors detected.");
                println("Supported editors: neovim, helix, emacs, kate, vscode, cursor, windsurf, zed");
                println("Run `super-c lsp install --editor=<name>` to configure one explicitly.");
                return 0;
            }
            if !tui::is_interactive_tty() {
                eprintln("No active editor terminal detected and stdin is not a TTY.");
                eprintln("Re-run with --all or --editor=<name>.");
                return 1;
            }
            let mut items = Vector::<tui::PickerItem>::new();
            for i in 0..found.len() {
                items.push(
                    tui::PickerItem {
                        label: String::from_str(editor_name(found[i].editor)),
                        detail: found[i].target_summary.clone(),
                        installed: found[i].already_installed,
                        selected: found[i].is_default_editor,
                    },
                );
            }
            let mut picker = tui::PickerState::new(items);
            let title = if opts.uninstall {
                "Super-C LSP — select editors to uninstall:"
            } else {
                "Super-C LSP — select editors to install:"
            };
            if !tui::run_picker(title, &mut picker) {
                println("Cancelled.");
                return 0;
            }
            for i in 0..picker.items.len() {
                if picker.items[i].selected {
                    targets.push(found[i].editor);
                }
            }
            if targets.len() == 0 {
                println("No editors selected.");
                return 0;
            }
        }
    }

    let mut rc: i32 = 0;
    for i in 0..targets.len() {
        let ed = targets[i];
        let res = if opts.uninstall {
            uninstall_editor(&env_cfg, ed)
        } else {
            install_editor(&env_cfg, ed)
        };
        if res.ok {
            println("  [ok] {}: {}", editor_name(res.editor), res.message.as_str());
            if !opts.uninstall && !opts.dry_run && active_host == Some(res.editor) {
                let hint = reload_hint(res.editor, &env_cfg);
                println("  -> {}", hint.as_str());
            }
        } else {
            eprintln("  [err] {}: {}", editor_name(res.editor), res.message.as_str());
            rc = 1;
        }
    }
    return rc;
}

// ============================================================================
// Base64 decoding and self-contained ZIP/VSIX extraction
// ============================================================================

/// Decode RFC 4648 base64 (ignoring ASCII whitespace).
pub(package) fn decode_base64(input: str) Result<Vector<u8>, String> {
    let mut out = Vector::<u8>::with_capacity(input.len() * 3 / 4 + 4);
    let mut vals: [u8; 4] = [0; 4];
    let mut count: usize = 0;
    let mut pad: usize = 0;

    for i in 0..input.len() {
        let b = input.byte_at(i);
        if b == b'\n' || b == b'\r' || b == b' ' || b == b'\t' {
            continue;
        }
        if b == b'=' {
            if count < 2 {
                return Err(String::from_str("invalid base64 padding"));
            }
            vals[count] = 0;
            count += 1;
            pad += 1;
        } else {
            if pad != 0 {
                return Err(String::from_str("unexpected data after base64 padding"));
            }
            let v: i32 = if b >= b'A' && b <= b'Z' {
                b - b'A'
            } else if b >= b'a' && b <= b'z' {
                (b - b'a') as i32 + 26
            } else if b >= b'0' && b <= b'9' {
                (b - b'0') as i32 + 52
            } else if b == b'+' {
                62
            } else if b == b'/' {
                63
            } else {
                return Err(String::from_str("invalid base64 character"));
            };
            vals[count] = v as u8;
            count += 1;
        }

        if count == 4 {
            out.push(vals[0] << 2 | vals[1] >> 4);
            if pad < 2 {
                out.push(vals[1] << 4 | vals[2] >> 2);
            }
            if pad < 1 {
                out.push(vals[2] << 6 | vals[3]);
            }
            count = 0;
            pad = 0;
        }
    }
    if count != 0 {
        return Err(String::from_str("truncated base64 input"));
    }
    return Ok(out);
}

/// Extract all `extension/...` files from a `.vsix` ZIP archive into `dest_dir`, verifying CRC32.
pub(package) fn extract_vsix_extension(zip: []u8, dest_dir: str, is_win: bool) Result<usize, String> {
    let mut pos: usize = 0;
    let mut extracted: usize = 0;
    while pos + 30 <= zip.len() {
        let sig = read_u32_le(&zip[pos..pos + 4]);
        if sig != 0x04034b50u32 {
            break;
        }
        let method = read_u16_le(&zip[pos + 8..pos + 10]);
        let expected_crc = read_u32_le(&zip[pos + 14..pos + 18]);
        let comp_size = read_u32_le(&zip[pos + 18..pos + 22]) as usize;
        let uncomp_size = read_u32_le(&zip[pos + 22..pos + 26]) as usize;
        let name_len = read_u16_le(&zip[pos + 26..pos + 28]) as usize;
        let extra_len = read_u16_le(&zip[pos + 28..pos + 30]) as usize;

        let name_off = pos + 30;
        let data_off = name_off + name_len + extra_len;
        if data_off + comp_size > zip.len() {
            return Err(String::from_str("truncated .vsix ZIP entry"));
        }
        let name = unsafe str::from_raw(&zip[name_off], name_len);
        let comp_slice = &zip[data_off..data_off + comp_size];
        pos = data_off + comp_size;

        if !name.starts_with("extension/") || name.ends_with("/") {
            continue;
        }
        let rel = name.slice(10, name.len());
        if !is_safe_rel_path(rel) {
            return Err(String::from_str("unsafe path in .vsix archive"));
        }

        let plain = if method == 0 {
            let mut v = Vector::<u8>::with_capacity(comp_size);
            for k in 0..comp_size {
                v.push(comp_slice[k]);
            }
            v
        } else if method == 8 {
            switch inflate::decompress(comp_slice) {
                Ok(v) => v,
                Err(_) => {
                    return Err(format("failed to inflate .vsix entry {}", rel));
                },
            }
        } else {
            return Err(format("unsupported ZIP compression method {}", method));
        };

        if plain.len() != uncomp_size || cksum::crc32(0, &plain) != expected_crc {
            return Err(format("CRC32 mismatch in .vsix entry {}", rel));
        }

        let out_path = join2(dest_dir, rel, is_win);
        if !write_bytes_with_dirs(&out_path, &plain) {
            return Err(format("failed to write {}", out_path.as_str()));
        }
        if !is_win && rel == "terminateProcess.sh" {
            let _ = fs::set_permissions(&out_path, 493u32); // 0o755
        }
        extracted += 1;
    }

    if extracted == 0 {
        return Err(String::from_str("no extension files found in .vsix archive"));
    }
    return Ok(extracted);
}

// ============================================================================
// Pure text, marker-block, path, and filesystem helpers
// ============================================================================

/// Insert or replace a marker-delimited managed block cleanly while preserving surrounding text.
pub(package) fn upsert_marked_block(existing: str, begin_mark: str, end_mark: str, block: str) String {
    if let Some(bi) = find_substr(existing, begin_mark) {
        let after_begin = bi + begin_mark.len();
        if let Some(ei_rel) = find_substr(existing.slice(after_begin, existing.len()), end_mark) {
            let mut end_idx = after_begin + ei_rel + end_mark.len();
            if end_idx < existing.len() && existing.byte_at(end_idx) == b'\r' {
                end_idx += 1;
            }
            if end_idx < existing.len() && existing.byte_at(end_idx) == b'\n' {
                end_idx += 1;
            }
            let mut out = String::with_capacity(existing.len() + block.len());
            out.push_str(existing.slice(0, bi));
            out.push_str(block);
            out.push_str(existing.slice(end_idx, existing.len()));
            return out;
        }
    }
    let mut out = String::with_capacity(existing.len() + block.len() + 2);
    out.push_str(existing);
    if existing.len() != 0 {
        if existing.byte_at(existing.len() - 1) != b'\n' {
            out.push_byte(b'\n');
        }
        out.push_byte(b'\n');
    }
    out.push_str(block);
    return out;
}

/// Remove a marker-delimited managed block, returning `(changed, updated_text)`.
pub(package) fn remove_marked_block(existing: str, begin_mark: str, end_mark: str) (bool, String) {
    let bi = switch find_substr(existing, begin_mark) {
        Some(v) => v,
        None => {
            return false, String::from_str(existing);
        },
    };
    let after_begin = bi + begin_mark.len();
    let ei_rel = switch find_substr(existing.slice(after_begin, existing.len()), end_mark) {
        Some(v) => v,
        None => {
            return false, String::from_str(existing);
        },
    };
    let mut end_idx = after_begin + ei_rel + end_mark.len();
    if end_idx < existing.len() && existing.byte_at(end_idx) == b'\r' {
        end_idx += 1;
    }
    if end_idx < existing.len() && existing.byte_at(end_idx) == b'\n' {
        end_idx += 1;
    }
    let mut start_idx = bi;
    if start_idx >= 2 && existing.byte_at(start_idx - 1) == b'\n' && existing.byte_at(start_idx - 2) == b'\n' {
        start_idx -= 1;
    }
    let mut out = String::with_capacity(existing.len());
    out.push_str(existing.slice(0, start_idx));
    out.push_str(existing.slice(end_idx, existing.len()));
    return true, out;
}

fn run_quiet_command(argv: []str) i32 {
    let mut cmd = process::Command::new(argv);
    cmd.stdin = process::Redirect::Null;
    cmd.stdout = process::Redirect::Null;
    cmd.stderr = process::Redirect::Null;
    let mut child = switch process::spawn(cmd) {
        Ok(c) => c,
        Err(_) => {
            return 1;
        },
    };
    return switch child.wait() {
        Ok(Code(c)) => c,
        _ => 1,
    };
}

fn read_text_file(path: str) Option<String> {
    let opts = fs::OpenOptions {
        read: true,
        write: false,
        append: false,
        truncate: false,
        create: false,
        create_new: false,
        mode: 0,
    };
    let mut f = switch fs::open(path, opts) {
        Ok(file) => file,
        Err(_) => {
            return None;
        },
    };
    let mut out = String::new();
    let mut buf: [u8; 4096] = [0; 4096];
    for _ in 0..4096 {
        let n = switch f.read(&mut buf[0..4096]) {
            Ok(k) => k,
            Err(_) => {
                return None;
            },
        };
        if n == 0 {
            break;
        }
        for i in 0..n {
            out.push_byte(buf[i]);
        }
    }
    return Some(out);
}

fn write_file_with_dirs(path: str, body: str) bool {
    let par = parent_dir(path);
    if par.len() != 0 {
        let _ = fs::mkdir_all(par);
    }
    return dutil::write_file_atomic(path, body);
}

fn write_bytes_with_dirs(path: str, body: []u8) bool {
    let par = parent_dir(path);
    if par.len() != 0 {
        let _ = fs::mkdir_all(par);
    }
    return dutil::write_file_atomic_bytes(path, body);
}

fn path_exists(path: str) bool {
    if path.len() == 0 {
        return false;
    }
    return switch fs::stat(path) {
        Ok(_) => true,
        Err(_) => false,
    };
}

fn find_on_path(path_env: str, bin: str, is_win: bool) String {
    if path_env.len() == 0 || bin.len() == 0 {
        return String::new();
    }
    let sep = if is_win {
        b';'
    } else {
        b':'
    };
    let mut start: usize = 0;
    for i in 0..=path_env.len() {
        if i == path_env.len() || path_env.byte_at(i) == sep {
            let dir = path_env.slice(start, i);
            if dir.len() != 0 {
                let cand = join2(dir, bin, is_win);
                if path_exists(&cand) {
                    return cand;
                }
                if is_win {
                    let cand_exe = join2(dir, format("{}.exe", bin).as_str(), true);
                    if path_exists(&cand_exe) {
                        return cand_exe;
                    }
                    let cand_cmd = join2(dir, format("{}.cmd", bin).as_str(), true);
                    if path_exists(&cand_cmd) {
                        return cand_cmd;
                    }
                }
            }
            start = i + 1;
        }
    }
    return String::new();
}

fn join2(a: str, b: str, is_win: bool) String {
    let sep = if is_win {
        b'\\'
    } else {
        b'/'
    };
    let mut out = String::with_capacity(a.len() + b.len() + 1);
    out.push_str(a);
    if a.len() != 0 && a.byte_at(a.len() - 1) != b'/' && a.byte_at(a.len() - 1) != b'\\' {
        out.push_byte(sep);
    }
    for i in 0..b.len() {
        let ch = b.byte_at(i);
        if is_win && ch == b'/' {
            out.push_byte(b'\\');
        } else {
            out.push_byte(ch);
        }
    }
    return out;
}

fn join3(a: str, b: str, c: str, is_win: bool) String {
    let ab = join2(a, b, is_win);
    return join2(&ab, c, is_win);
}

const fn parent_dir<'a>(path: str<'a>) str<'a> {
    let mut k = path.len();
    while k > 0 && path.byte_at(k - 1) != b'/' && path.byte_at(k - 1) != b'\\' {
        k -= 1;
    }
    if k <= 1 {
        return path.slice(0, k);
    }
    return path.slice(0, k - 1);
}

fn shorten_home(path: str, home: str) String {
    if home.len() != 0 && path.starts_with(home) && path.len() > home.len() {
        let next = path.byte_at(home.len());
        if next == b'/' || next == b'\\' {
            let mut out = String::with_capacity(1 + path.len() - home.len());
            out.push_byte(b'~');
            out.push_str(path.slice(home.len(), path.len()));
            return out;
        }
    }
    return String::from_str(path);
}

const fn is_safe_rel_path(rel: str) bool {
    if rel.len() == 0 || rel.byte_at(0) == b'/' || rel.byte_at(0) == b'\\' {
        return false;
    }
    let mut start: usize = 0;
    for i in 0..=rel.len() {
        if i == rel.len() || rel.byte_at(i) == b'/' || rel.byte_at(i) == b'\\' {
            let seg = rel.slice(start, i);
            if seg == ".." || seg == "." || seg.len() == 0 {
                return false;
            }
            start = i + 1;
        }
    }
    return true;
}

fn escape_dq(s: str) String {
    let mut out = String::with_capacity(s.len() + 8);
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if c == b'\\' || c == b'"' {
            out.push_byte(b'\\');
        }
        out.push_byte(c);
    }
    return out;
}

fn to_lower_ascii(s: str) String {
    let mut out = String::with_capacity(s.len());
    for i in 0..s.len() {
        let c = s.byte_at(i);
        if c >= b'A' && c <= b'Z' {
            out.push_byte(c + 32);
        } else {
            out.push_byte(c);
        }
    }
    return out;
}

fn path_basename_lower(p: str) String {
    let mut s = trim_ascii(p);
    // Strip trailing arguments if e.g. VISUAL="code --wait".
    for i in 0..s.len() {
        if s.byte_at(i) == b' ' {
            s = s.slice(0, i);
            break;
        }
    }
    let mut k = s.len();
    while k > 0 && s.byte_at(k - 1) != b'/' && s.byte_at(k - 1) != b'\\' {
        k -= 1;
    }
    return to_lower_ascii(s.slice(k, s.len()));
}

const fn trim_ascii<'a>(s: str<'a>) str<'a> {
    let mut a: usize = 0;
    let mut b = s.len();
    while a < b && is_ws(s.byte_at(a)) {
        a += 1;
    }
    while b > a && is_ws(s.byte_at(b - 1)) {
        b -= 1;
    }
    return s.slice(a, b);
}

const fn is_ws(c: u8) bool {
    return c == b' ' || c == b'\t' || c == b'\n' || c == b'\r';
}

const fn find_substr(hay: str, needle: str) Option<usize> {
    if needle.len() == 0 {
        return Some(0);
    }
    if needle.len() > hay.len() {
        return None;
    }
    let limit = hay.len() - needle.len();
    for i in 0..=limit {
        let mut ok = true;
        for k in 0..needle.len() {
            if hay.byte_at(i + k) != needle.byte_at(k) {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(i);
        }
    }
    return None;
}

const fn contains_str(hay: str, needle: str) bool {
    return !find_substr(hay, needle).is_none();
}

fn contains_ci(hay: str, needle_lower: str) bool {
    let h = to_lower_ascii(hay);
    return contains_str(&h, needle_lower);
}

const fn read_u16_le(b: []u8) u16 {
    return b[0] as u16 | b[1] as u16 << 8;
}

const fn read_u32_le(b: []u8) u32 {
    return b[0] as u32 | b[1] as u32 << 8 | b[2] as u32 << 16 | b[3] as u32 << 24;
}
