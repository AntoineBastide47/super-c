// Tests for `super-c lsp` editor detection, checklist TUI state machine, config transforms,
// bundled `.vsix` ZIP extraction, and isolated install/uninstall across all supported editors.
import lsp::install as inst;
import lsp::install_assets as assets;
import lsp::install_tui as tui;
import std::platform::fs;
import std::platform::process;

fn make_picker_items() Vector<tui::PickerItem> {
    let mut items = Vector::<tui::PickerItem>::new();
    items.push(
        tui::PickerItem {
            label: String::from_str("Neovim"),
            detail: String::from_str("~/.config/nvim/plugin/super_c.lua"),
            installed: true,
            selected: false,
        },
    );
    items.push(
        tui::PickerItem {
            label: String::from_str("Helix"),
            detail: String::from_str("~/.config/helix/languages.toml"),
            installed: false,
            selected: false,
        },
    );
    items.push(
        tui::PickerItem {
            label: String::from_str("VS Code"),
            detail: String::from_str("bundled .vsix extension"),
            installed: false,
            selected: false,
        },
    );
    return items;
}

@test
fn tui_picker_keys_and_render() {
    let mut st = tui::PickerState::new(make_picker_items());
    assert_eq(st.cursor, 0usize);
    assert_eq(st.selected_count(), 0usize);

    // Up wraps to last item; Down wraps back to 0.
    assert(st.handle_key(tui::Key::Up) == tui::PickerAction::Continue, "up continues");
    assert_eq(st.cursor, 2usize);
    assert(st.handle_key(tui::Key::Down) == tui::PickerAction::Continue, "down continues");
    assert_eq(st.cursor, 0usize);

    // Space toggles current item on and off.
    assert(st.handle_key(tui::Key::Space) == tui::PickerAction::Continue, "space toggles on");
    assert(st.items[0].selected, "item 0 selected");
    assert_eq(st.selected_count(), 1usize);
    assert(st.handle_key(tui::Key::Space) == tui::PickerAction::Continue, "space toggles off");
    assert(!st.items[0].selected, "item 0 deselected");
    assert_eq(st.selected_count(), 0usize);

    // `a` selects all items.
    assert(st.handle_key(tui::Key::SelectAll) == tui::PickerAction::Continue, "a selects all");
    assert_eq(st.selected_count(), 3usize);
    assert(st.items[0].selected && st.items[1].selected && st.items[2].selected, "all checked");

    // `Esc` clears all selections.
    assert(st.handle_key(tui::Key::Escape) == tui::PickerAction::Continue, "esc clears");
    assert_eq(st.selected_count(), 0usize);

    // Move to item 1, select it, render, confirm, cancel.
    let _ = st.handle_key(tui::Key::Down);
    let _ = st.handle_key(tui::Key::Space);
    assert_eq(st.selected_count(), 1usize);
    let mut frame = String::new();
    let lines = st.render("Select editors:", &mut frame);
    assert_eq(lines, 5usize);
    assert(frame.as_str().find("[x] Helix") >= 0, "selected item rendered");
    assert(frame.as_str().find("(installed)") >= 0, "installed badge rendered");
    assert(frame.as_str().find("(1 selected)") >= 0, "selection count rendered");
    assert(st.handle_key(tui::Key::Enter) == tui::PickerAction::Confirm, "enter confirms");
    assert(st.handle_key(tui::Key::Quit) == tui::PickerAction::Cancel, "q cancels");
}

@test
fn host_editor_detection_matrix() {
    // Neovim terminal.
    let mut p = inst::HostProbe::empty();
    p.nvim = String::from_str("/tmp/nvim.sock");
    assert(inst::detect_host_from_probe(&p) == Some(inst::Editor::Neovim), "nvim env");

    // Emacs terminal.
    let mut p2 = inst::HostProbe::empty();
    p2.inside_emacs = String::from_str("29.4,comint");
    assert(inst::detect_host_from_probe(&p2) == Some(inst::Editor::Emacs), "emacs env");

    // Zed terminal.
    let mut p3 = inst::HostProbe::empty();
    p3.zed_term = String::from_str("true");
    assert(inst::detect_host_from_probe(&p3) == Some(inst::Editor::Zed), "zed env");

    // VS Code vs Cursor vs Windsurf disambiguation when all set TERM_PROGRAM=vscode.
    let mut pv = inst::HostProbe::empty();
    pv.term_program = String::from_str("vscode");
    assert(inst::detect_host_from_probe(&pv) == Some(inst::Editor::VSCode), "plain vscode");

    let mut pc = inst::HostProbe::empty();
    pc.term_program = String::from_str("vscode");
    pc.bundle_id = String::from_str("com.todesktop.230313mzl4w4u92");
    assert(inst::detect_host_from_probe(&pc) == Some(inst::Editor::Cursor), "cursor bundle id");

    let mut pw = inst::HostProbe::empty();
    pw.term_program = String::from_str("vscode");
    pw.vscode_askpass_node = String::from_str("/Applications/Windsurf.app/Contents/MacOS/Windsurf");
    assert(inst::detect_host_from_probe(&pw) == Some(inst::Editor::Windsurf), "windsurf askpass path");

    // Kate via ancestor process walk.
    let mut pk = inst::HostProbe::empty();
    pk.ancestors.push(String::from_str("/bin/zsh"));
    pk.ancestors.push(String::from_str("/usr/bin/kate"));
    assert(inst::detect_host_from_probe(&pk) == Some(inst::Editor::Kate), "kate ancestor");

    // Multiplexer suppresses stale host editor signals.
    let mut pm = inst::HostProbe::empty();
    pm.term_program = String::from_str("vscode");
    pm.in_mux = true;
    assert(inst::detect_host_from_probe(&pm).is_none(), "tmux suppresses host detection");

    // Ancestor walk stops at tmux.
    let mut pt = inst::HostProbe::empty();
    pt.ancestors.push(String::from_str("/bin/zsh"));
    pt.ancestors.push(String::from_str("/opt/homebrew/bin/tmux"));
    pt.ancestors.push(String::from_str("/Applications/Cursor.app/Contents/MacOS/Cursor"));
    assert(inst::detect_host_from_probe(&pt).is_none(), "ancestor walk stops at tmux");

    // Linux /proc/<pid>/stat ppid parsing with spaces and nested parens in comm.
    assert(inst::parse_linux_ppid("42 (my (app) name) S 9876 42 42 0 -1") == Some(9876u32), "linux ppid");
}

@test
fn parse_install_opts_matrix() {
    let a1: [str; 5] = ["super-c", "lsp", "install", "--editor=nvim,hx,zed", "--dry-run"];
    let o1 = inst::parse_install_opts(&a1[0..5]);
    assert(o1.explicit_subcmd, "explicit install");
    assert(!o1.uninstall, "not uninstall");
    assert(o1.dry_run, "dry run");
    assert_eq(o1.bad_arg.len(), 0usize);
    assert_eq(o1.editors.len(), 3usize);
    assert(o1.editors[0] == inst::Editor::Neovim, "nvim alias");
    assert(o1.editors[1] == inst::Editor::Helix, "hx alias");
    assert(o1.editors[2] == inst::Editor::Zed, "zed");

    let a2: [str; 4] = ["super-c", "lsp", "uninstall", "--all"];
    let o2 = inst::parse_install_opts(&a2[0..4]);
    assert(o2.uninstall && o2.all, "uninstall all");

    let a3: [str; 4] = ["super-c", "lsp", "install", "--editor=bogus"];
    let o3 = inst::parse_install_opts(&a3[0..4]);
    assert(o3.bad_arg.len() != 0, "rejects unknown editor");
}

@test
fn marked_block_and_json_transforms() {
    // Marked block append, idempotent update, and clean removal.
    let init_txt = "[language-server.other]\ncommand = \"other\"\n";
    let b1 = "# >>> super-c lsp >>>\nv1\n# <<< super-c lsp <<<\n";
    let b2 = "# >>> super-c lsp >>>\nv2\n# <<< super-c lsp <<<\n";
    let s1 = inst::upsert_marked_block(init_txt, "# >>> super-c lsp >>>", "# <<< super-c lsp <<<", b1);
    assert(s1.as_str().find("other") >= 0 && s1.as_str().find("v1") >= 0, "appended block");
    let s2 = inst::upsert_marked_block(&s1, "# >>> super-c lsp >>>", "# <<< super-c lsp <<<", b2);
    assert(s2.as_str().find("v1") < 0 && s2.as_str().find("v2") >= 0, "replaced block");
    let (changed, s3) = inst::remove_marked_block(&s2, "# >>> super-c lsp >>>", "# <<< super-c lsp <<<");
    assert(changed, "removed block");
    assert_eq(s3.as_str(), init_txt);

    // Kate JSONC merge preserves other servers and rejects invalid JSON.
    let kate_in = "{\n  // comment\n  \"servers\": {\n    \"rust\": { \"command\": [\"rust-analyzer\"] },\n  }\n}\n";
    let kate_out = inst::upsert_kate_json(kate_in, "super-c").unwrap();
    assert(kate_out.as_str().find("\"rust\"") >= 0, "preserved rust server");
    assert(kate_out.as_str().find("\"super-c\"") >= 0, "added super-c server");
    assert(kate_out.as_str().find("^Super-C$") >= 0, "kate highlighting regex");
    let (krem, kate_after) = inst::remove_kate_json(&kate_out).unwrap();
    assert(krem, "removed super-c from kate");
    assert(
        kate_after.as_str().find("\"rust\"") >= 0 && kate_after.as_str().find("\"super-c\"") < 0,
        "clean kate remove",
    );
    assert(inst::upsert_kate_json("{bad json", "super-c").is_err(), "refuses corrupt kate json");

    // Zed JSONC settings merge and remove.
    let zed_in = "{ /* comment */ \"theme\": \"One Dark\", }\n";
    let zed_out = inst::upsert_zed_settings_json(zed_in, "/opt/super-c").unwrap();
    assert(zed_out.as_str().find("\"One Dark\"") >= 0 && zed_out.as_str().find("/opt/super-c") >= 0, "zed merged");
    let (zrem, zed_after) = inst::remove_zed_settings_json(&zed_out).unwrap();
    assert(zrem && zed_after.as_str().find("/opt/super-c") < 0, "zed removed");
}

@test
fn bundled_vsix_decodes_and_extracts_cleanly() {
    let vsix = inst::decode_base64(assets::vscode_vsix_b64()).unwrap();
    assert(vsix.len() > 10000, "bundled vsix is non-trivial");
    assert_eq(vsix[0], b'P');
    assert_eq(vsix[1], b'K');
    assert_eq(vsix[2], 3u8);
    assert_eq(vsix[3], 4u8);
}

fn read_all(path: str) String {
    let opts = fs::OpenOptions {
        read: true,
        write: false,
        append: false,
        truncate: false,
        create: false,
        create_new: false,
        mode: 0,
    };
    let mut f = fs::open(path, opts).unwrap();
    let mut out = String::new();
    let mut buf: [u8; 4096] = [0; 4096];
    for _ in 0..4096 {
        let n = f.read(&mut buf[0..4096]).unwrap();
        if n == 0 {
            break;
        }
        for i in 0..n {
            out.push_byte(buf[i]);
        }
    }
    return out;
}

@test
fn install_and_uninstall_all_editors_isolated() {
    let tmp_root = fs::temp_dir().unwrap();
    let pid = process::pid().unwrap();
    let base = format("{}/sc-lsp-inst-test-{}", &tmp_root, pid);
    let _ = fs::remove_all(&base);
    fs::mkdir_all(&base).unwrap();

    let home = format("{}/home", &base);
    let xdg_cfg = format("{}/.config", &home);
    let xdg_data = format("{}/.local/share", &home);
    // Create editor config/ext directories so detection discovers all 8 editors.
    fs::mkdir_all(format("{}/nvim", &xdg_cfg).as_str()).unwrap();
    fs::mkdir_all(format("{}/helix", &xdg_cfg).as_str()).unwrap();
    fs::mkdir_all(format("{}/.emacs.d", &home).as_str()).unwrap();
    fs::mkdir_all(format("{}/kate", &xdg_cfg).as_str()).unwrap();
    fs::mkdir_all(format("{}/.vscode/extensions", &home).as_str()).unwrap();
    fs::mkdir_all(format("{}/.cursor/extensions", &home).as_str()).unwrap();
    fs::mkdir_all(format("{}/.windsurf/extensions", &home).as_str()).unwrap();
    fs::mkdir_all(format("{}/zed", &xdg_cfg).as_str()).unwrap();

    let env = inst::InstallEnv {
        home: home.clone(),
        xdg_config: xdg_cfg.clone(),
        xdg_data: xdg_data.clone(),
        local_app_data: String::new(),
        app_data: String::new(),
        path_env: String::new(),
        server_cmd: String::from_str("/opt/bin/super-c"),
        visual_editor: String::from_str("nvim"),
        is_macos: false,
        is_windows: false,
        dry_run: false,
        skip_cli_spawn: true,
        skip_system_apps: true,
    };

    let found_before = inst::detect_installed(&env);
    assert_eq(found_before.len(), 8usize);
    assert(found_before[0].is_default_editor, "VISUAL=nvim flagged as default");
    for i in 0..found_before.len() {
        assert(!found_before[i].already_installed, "clean before install");
    }

    // Install all 8 editors.
    let all = inst::all_editors();
    for i in 0..8usize {
        let r = inst::install_editor(&env, all[i]);
        assert(r.ok, r.message.as_str());
    }

    // Verify key generated files.
    let nvim_lua = read_all(format("{}/nvim/plugin/super_c.lua", &xdg_cfg).as_str());
    assert(nvim_lua.as_str().find("/opt/bin/super-c") >= 0 && nvim_lua.as_str().find("vim.lsp.config") >= 0, "nvim lua");
    let helix_toml = read_all(format("{}/helix/languages.toml", &xdg_cfg).as_str());
    assert(helix_toml.as_str().find("[language-server.super-c]") >= 0, "helix toml");
    let emacs_el = read_all(format("{}/.emacs.d/super-c-lsp.el", &home).as_str());
    assert(emacs_el.as_str().find("eglot-server-programs") >= 0, "emacs el");
    let kate_json = read_all(format("{}/kate/lspclient/settings.json", &xdg_cfg).as_str());
    assert(kate_json.as_str().find("^Super-C$") >= 0, "kate json");
    let kate_xml = read_all(format("{}/org.kde.syntax-highlighting/syntax/super-c.xml", &xdg_data).as_str());
    assert(kate_xml.as_str().find("*.spc") >= 0, "kate xml");
    let vsc_pkg = read_all(format("{}/.vscode/extensions/super-c.super-c-0.1.0/package.json", &home).as_str());
    assert(vsc_pkg.as_str().find("\"super-c\"") >= 0, "vscode unpacked package.json");
    let vsc_js = read_all(format("{}/.vscode/extensions/super-c.super-c-0.1.0/extension.js", &home).as_str());
    assert(vsc_js.len() > 100000, "vscode bundled extension.js extracted");
    let cur_pkg = read_all(format("{}/.cursor/extensions/super-c.super-c-0.1.0/package.json", &home).as_str());
    assert(cur_pkg.as_str().find("\"super-c\"") >= 0, "cursor unpacked package.json");
    let ws_pkg = read_all(format("{}/.windsurf/extensions/super-c.super-c-0.1.0/package.json", &home).as_str());
    assert(ws_pkg.as_str().find("\"super-c\"") >= 0, "windsurf unpacked package.json");
    let zed_toml = read_all(format("{}/super-c/zed-extension/extension.toml", &xdg_data).as_str());
    assert(zed_toml.as_str().find("id = \"super-c\"") >= 0, "zed extension.toml");
    let zed_settings = read_all(format("{}/zed/settings.json", &xdg_cfg).as_str());
    assert(zed_settings.as_str().find("/opt/bin/super-c") >= 0, "zed settings pinned binary");

    // Re-detect: all 8 must now report already_installed.
    let found_after = inst::detect_installed(&env);
    for i in 0..found_after.len() {
        assert(found_after[i].already_installed, "installed after install_editor");
    }

    // Re-install must be idempotent (Helix block appears exactly once).
    let _ = inst::install_editor(&env, inst::Editor::Helix);
    let helix_toml_2 = read_all(format("{}/helix/languages.toml", &xdg_cfg).as_str());
    assert_eq(helix_toml_2.as_str(), helix_toml.as_str());

    // Uninstall all 8 editors and verify cleanup.
    for i in 0..8usize {
        let r = inst::uninstall_editor(&env, all[i]);
        assert(r.ok, r.message.as_str());
    }
    let found_cleaned = inst::detect_installed(&env);
    for i in 0..found_cleaned.len() {
        assert(!found_cleaned[i].already_installed, "clean after uninstall");
    }

    // Verify reload hints for all editors (macOS vs Linux/Windows command palette shortcut).
    let mac_env = inst::InstallEnv {
        home: home.clone(),
        xdg_config: xdg_cfg.clone(),
        xdg_data: xdg_data.clone(),
        local_app_data: String::new(),
        app_data: String::new(),
        path_env: String::new(),
        server_cmd: String::from_str("super-c"),
        visual_editor: String::new(),
        is_macos: true,
        is_windows: false,
        dry_run: false,
        skip_cli_spawn: true,
        skip_system_apps: true,
    };
    assert(
        inst::reload_hint(inst::Editor::VSCode, &mac_env).as_str().find("Cmd+Shift+P") >= 0,
        "mac vscode reload hint",
    );
    assert(inst::reload_hint(inst::Editor::Cursor, &env).as_str().find("Ctrl+Shift+P") >= 0, "linux cursor reload hint");
    assert(inst::reload_hint(inst::Editor::Neovim, &env).as_str().find(":source ") >= 0, "nvim reload hint");
    assert(inst::reload_hint(inst::Editor::Helix, &env).as_str().find(":config-reload") >= 0, "helix reload hint");
    assert(inst::reload_hint(inst::Editor::Emacs, &env).as_str().find("load-file") >= 0, "emacs reload hint");
    assert(inst::reload_hint(inst::Editor::Kate, &env).as_str().find("Restart Kate") >= 0, "kate reload hint");
    assert(inst::reload_hint(inst::Editor::Zed, &mac_env).as_str().find("zed: install dev extension") >= 0, "zed hint");

    let _ = fs::remove_all(&base);
}
