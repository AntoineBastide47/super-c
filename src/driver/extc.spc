// External C library link-flag collector: scans live `@link` attributes across loaded
// modules and writes `<gen_root>/__ldflags` (unlinking it when empty). Prepends `-l`
// unless a flag starts with `-`, and seeds target `libm` on POSIX. Caller runs after
// `platform_filter`.
import stdio;
import ast::ast as *;
import std::platform::fs;
import module::loader as loader;
import driver::util as *;
import ir::cpu_features as cf;
import target::table as tgt;

/// Collect `@link` flags from all live modules into `<gen_root>/__ldflags`.
/// Sets `*err = true` on write failure and never clears an already-set `*err`.
pub(package) fn ext_c_collect(p: &mut loader::Package, err: &mut bool, target: i32) {
    let root = p.gen_root.as_str();
    let mut ld = Vector::<String>::new();
    // Seed libm here rather than via `@link` on prelude's extern block: that block declares
    // float math for all targets, while glibc splits libm from libc and Windows/wasm do not use `-lm`.
    let libm = tgt::os(target).libm;
    if libm.len() != 0 {
        ld.push(String::from_str(libm));
    }
    let is_wasm = switch tgt::target_of(target, p.arch) {
        Some(r) => r.obj == tgt::OBJ_WASM,
        None => false,
    };
    if is_wasm && cf::has(p.features, cf::F_ATOMICS) {
        ld.push(String::from_str("-Wl,--shared-memory"));
        ld.push(String::from_str("-Wl,--import-memory"));
    }
    let n = p.modules.len();
    for m in 0..n {
        if !p.modules[m].has_ast {
            continue;
        }
        let src = p.modules[m].source.as_str().ptr() as *const char;
        let ap = p.module_ast_const(m as ModuleId);
        let rootn = ap.root;
        let live = ap.at_const(rootn).as_data.program.items;
        let live_ids = ap.list(live);
        for ai in 0..ap.attrs.len() {
            let at = ap.attrs[ai];
            if at.kind != AttrKind::ATTR_C_LINK as u8 || at.str_span.end <= at.str_span.start {
                continue;
            }
            // `platform_filter` compacts `program.items` without removing entries from `ap.attrs`;
            // skip attributes whose owning top-level item was gated out for this target.
            if at.owner != rootn {
                let mut owner_live = false;
                for li in 0..live.len {
                    if live_ids[li as usize] == at.owner {
                        owner_live = true;
                        break;
                    }
                }
                if !owner_live {
                    continue;
                }
            }
            let vl = (at.str_span.end - at.str_span.start) as i32;
            // Safety: `at.str_span` is a validated byte range within `p.modules[m].source`.
            let v = unsafe (src + at.str_span.start);
            let mut flag = String::new();
            if unsafe *v != '-' as char {
                flag.push_str("-l");
            }
            flag.push_str(unsafe str::from_raw(v as *const u8, vl as usize));
            let mut dup = false;
            for k in 0..ld.len() {
                if ld[k].as_str() == flag.as_str() {
                    dup = true;
                    break;
                }
            }
            if !dup {
                ld.push(flag);
            }
        }
    }
    let mut ldpath = build_out_path(root, "__ldflags", "");
    if ld.len() != 0 {
        // Binary mode prevents CRLF line endings on Windows.
        let f = stdio::fopen(&ldpath, "wb");
        let mut ok = f != null;
        if ok {
            for k in 0..ld.len() {
                ok = unsafe stdio::fprintf(f, "%s\n".ptr() as *const char, ld[k].cstr()) >= 0 && ok;
            }
            ok = unsafe stdio::fclose(f) == 0 && ok;
        }
        if !ok {
            unsafe stdio::perror(ldpath.cstr());
            *err = true;
        }
    } else {
        let _ = fs::unlink(&ldpath);
    }
}
