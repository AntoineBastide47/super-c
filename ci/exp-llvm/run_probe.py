#!/usr/bin/env python3
"""5-Target 2-Stage Binary Comparison + Profiling Probe: Clang (-O3 + Full LTO) vs Super-C LIR."""
import bisect
import concurrent.futures
import gzip
import json
import os
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tarfile
import tempfile
import time

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
EXP_DIR = os.path.dirname(os.path.abspath(__file__))


def cpu_info():
    sysname = platform.system()
    ncpu = os.cpu_count() or 1
    model = platform.machine()
    try:
        if sysname == "Linux":
            txt = open("/proc/cpuinfo").read()
            m = re.search(r"model name\s*:\s*(.+)", txt)
            if m:
                model = m.group(1).strip()
            else:
                out = subprocess.check_output(["lscpu"], text=True, stderr=subprocess.DEVNULL)
                m = re.search(r"Model name:\s*(.+)", out)
                if m:
                    model = m.group(1).strip()
        elif sysname == "Darwin":
            model = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
        elif sysname == "Windows":
            out = subprocess.check_output(
                ["powershell", "-NoProfile", "-Command", "(Get-CimInstance Win32_Processor).Name"],
                text=True,
                stderr=subprocess.DEVNULL,
            ).strip()
            if out:
                model = out.splitlines()[0].strip()
    except Exception:
        pass
    return model, ncpu


def find_exe(candidates, required=True):
    for c in candidates:
        if not c:
            continue
        if os.path.isabs(c) and os.path.exists(c):
            return c
        w = shutil.which(c)
        if w:
            return w
    if not required:
        return None
    raise RuntimeError(f"None of {candidates} found in PATH")


def mingw_root():
    if os.environ.get("MINGW_ROOT") and os.path.isdir(os.environ["MINGW_ROOT"]):
        return os.environ["MINGW_ROOT"]
    gcc = shutil.which("gcc")
    if gcc:
        return os.path.abspath(os.path.join(os.path.dirname(gcc), ".."))
    raise RuntimeError("Cannot locate mingw64 root")


def mingw_search_flags(mroot):
    flags = [f"--target=x86_64-w64-mingw32", f"--sysroot={mroot}"]
    gcc = shutil.which("gcc")
    if gcc:
        try:
            out = subprocess.check_output([gcc, "-print-search-dirs"], text=True, stderr=subprocess.DEVNULL)
            for line in out.splitlines():
                if line.startswith("libraries:"):
                    val = line.split("=", 1)[1].strip()
                    for p in val.split(os.pathsep):
                        p = p.strip()
                        if p and os.path.isdir(p):
                            flags.append(f"-L{p}")
        except Exception:
            pass
    # Ensure mingw include & lib dirs are visible
    for sub in ["x86_64-w64-mingw32/include", "include"]:
        d = os.path.join(mroot, sub)
        if os.path.isdir(d):
            flags.extend(["-isystem", d])
    for sub in ["x86_64-w64-mingw32/lib", "lib"]:
        d = os.path.join(mroot, sub)
        if os.path.isdir(d):
            flags.append(f"-L{d}")
    return flags


def toolchain_for(target):
    tc = {"target": target}
    if target == "macos":
        tc["clang"] = find_exe(["/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang", "clang"])
        tc["clangxx"] = find_exe(["/opt/homebrew/opt/llvm/bin/clang++", "/usr/local/opt/llvm/bin/clang++", "clang++", "c++"])
        tc["llvm_link"] = find_exe(["/opt/homebrew/opt/llvm/bin/llvm-link", "/usr/local/opt/llvm/bin/llvm-link", "llvm-link"])
        tc["objdump"] = find_exe(["/opt/homebrew/opt/llvm/bin/llvm-objdump", "objdump"])
        tc["nm"] = find_exe(["/opt/homebrew/opt/llvm/bin/llvm-nm", "nm"])
        tc["sdk"] = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
        tc["binext"] = ""
    elif target in ("linux", "linux_arm64"):
        l23 = os.environ.get("LLVM23_BIN", "/opt/llvm23/bin")
        tc["clang"] = find_exe([os.path.join(l23, "clang"), "clang-23", "clang-20", "clang-19", "clang-18", "clang"])
        tc["clangxx"] = find_exe([os.path.join(l23, "clang++"), "clang++-23", "clang++-20", "clang++-19", "clang++-18", "clang++", "g++", "c++"])
        tc["llvm_link"] = find_exe([os.path.join(l23, "llvm-link"), "llvm-link-23", "llvm-link-20", "llvm-link-19", "llvm-link-18", "llvm-link"])
        tc["objdump"] = find_exe([os.path.join(l23, "llvm-objdump"), "llvm-objdump-23", "llvm-objdump-20", "llvm-objdump-19", "llvm-objdump-18", "llvm-objdump", "objdump"])
        tc["nm"] = find_exe([os.path.join(l23, "llvm-nm"), "llvm-nm-23", "llvm-nm-20", "llvm-nm-19", "llvm-nm-18", "llvm-nm", "nm"])
        tc["binext"] = ""
    elif target == "windows":
        tc["clang"] = find_exe([r"C:\msys64\clang64\bin\clang.exe", r"C:\Program Files\LLVM\bin\clang.exe", "clang.exe", "clang"], required=False)
        tc["clangxx"] = find_exe([r"C:\msys64\clang64\bin\clang++.exe", r"C:\Program Files\LLVM\bin\clang++.exe", "clang++.exe", "g++.exe", "clang++", "g++"], required=False)
        tc["llvm_link"] = find_exe([r"C:\msys64\clang64\bin\llvm-link.exe", r"C:\Program Files\LLVM\bin\llvm-link.exe", "llvm-link.exe", "llvm-link"], required=False)
        tc["objdump"] = find_exe([r"C:\msys64\clang64\bin\llvm-objdump.exe", r"C:\Program Files\LLVM\bin\llvm-objdump.exe", "llvm-objdump.exe", "objdump.exe", "objdump"], required=False)
        tc["nm"] = find_exe([r"C:\msys64\clang64\bin\llvm-nm.exe", r"C:\Program Files\LLVM\bin\llvm-nm.exe", "llvm-nm.exe", "nm.exe", "nm"], required=False)
        if not tc["clang"] or "clang64" in tc["clang"].lower():
            tc["mflags"] = []
        else:
            tc["mroot"] = mingw_root()
            tc["mflags"] = mingw_search_flags(tc["mroot"])
        tc["binext"] = ".exe"
    elif target == "wasm":
        wasi = os.path.expanduser(os.environ.get("WASI_SDK_PATH", "~/wasi-sdk"))
        tc["wasi"] = wasi
        tc["clang"] = find_exe([os.path.join(wasi, "bin", "clang"), "clang"])
        tc["clangxx"] = find_exe(["clang++", "g++", "c++"])
        tc["llvm_link"] = find_exe([os.path.join(wasi, "bin", "llvm-link"), "/opt/llvm23/bin/llvm-link", "llvm-link-20", "llvm-link-19", "llvm-link-18", "llvm-link"])
        tc["objdump"] = find_exe([os.path.join(wasi, "bin", "llvm-objdump"), "llvm-objdump", "objdump"])
        tc["nm"] = find_exe([os.path.join(wasi, "bin", "llvm-nm"), "llvm-nm", "nm"])
        tc["wasmtime"] = find_exe([os.path.expanduser("~/.wasmtime/bin/wasmtime"), "wasmtime"])
        tc["binext"] = ""
    else:
        raise RuntimeError(f"Unknown target {target}")
    if tc.get("clang"):
        ver = subprocess.check_output([tc["clang"], "--version"], text=True).splitlines()[0]
    else:
        ver = "bundled"
    tc["clang_ver"] = ver
    return tc


def read_shell_tokens(path):
    if not os.path.exists(path):
        return []
    return shlex.split(open(path).read())


def measure_proc(cmd, cwd=None, env=None):
    """Run cmd and return dict(wall_s, cpu_s, user_s, sys_s, rss_mib, exit)."""
    t0 = time.perf_counter()
    if platform.system() != "Windows":
        import resource
        r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        t1 = time.perf_counter()
        r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        user_s = max(0.0, r1.ru_utime - r0.ru_utime)
        sys_s = max(0.0, r1.ru_stime - r0.ru_stime)
        rss = r1.ru_maxrss / (1024.0 * 1024.0) if platform.system() == "Darwin" else r1.ru_maxrss / 1024.0
        return {
            "wall_s": t1 - t0,
            "cpu_s": user_s + sys_s,
            "user_s": user_s,
            "sys_s": sys_s,
            "rss_mib": rss,
            "exit": p.returncode,
            "stderr": p.stderr.decode("utf-8", "replace")[-2000:],
        }
    else:
        # Windows: measure process + job-object/child CPU via powershell or GetProcessTimes
        import ctypes
        from ctypes import wintypes
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out, err = p.communicate()
        t1 = time.perf_counter()
        c_t = wintypes.FILETIME()
        e_t = wintypes.FILETIME()
        k_t = wintypes.FILETIME()
        u_t = wintypes.FILETIME()
        user_s = sys_s = 0.0
        try:
            ctypes.windll.kernel32.GetProcessTimes(
                int(p._handle), ctypes.byref(c_t), ctypes.byref(e_t), ctypes.byref(k_t), ctypes.byref(u_t)
            )
            def ft_s(ft):
                return ((ft.dwHighDateTime << 32) | ft.dwLowDateTime) / 1e7
            user_s = ft_s(u_t)
            sys_s = ft_s(k_t)
        except Exception:
            pass
        return {
            "wall_s": t1 - t0,
            "cpu_s": user_s + sys_s,
            "user_s": user_s,
            "sys_s": sys_s,
            "rss_mib": 0.0,
            "exit": p.returncode,
            "stderr": err.decode("utf-8", "replace")[-2000:],
        }


def run_clang_lto(tc, ll_files, ldflags, out_path, jobs, strip=True):
    """Compile all ll_files with clang -O3 -flto=full in parallel, then LTO-link into out_path."""
    target = tc["target"]
    obj_dir = tempfile.mkdtemp(prefix="clang_lto_")
    t0 = time.perf_counter()
    if platform.system() != "Windows":
        import resource
        r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        base_c = [tc["clang"], "-O3", "-flto=full", "-fno-stack-protector", "-fomit-frame-pointer", "-ffp-contract=off", "-Wno-override-module"]
        if target == "macos":
            base_c += ["-isysroot", tc["sdk"]]
        elif target == "windows":
            base_c += tc["mflags"]
        elif target == "wasm":
            base_c += [f"--sysroot={os.path.join(tc['wasi'], 'share', 'wasi-sysroot')}"]

        objs = []
        def compile_one(ll):
            bn = os.path.basename(ll)
            o = os.path.join(obj_dir, bn[:-3] + ".o")
            cmd = base_c + (["-fno-builtin"] if bn.startswith("__nb__") else []) + ["-c", ll, "-o", o]
            r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            if r.returncode != 0:
                raise RuntimeError(f"clang -c {ll} failed:\n{r.stderr.decode('utf-8','replace')[-1500:]}")
            return o

        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            objs = list(ex.map(compile_one, ll_files))

        # Write response file so Windows doesn't hit 32KB command line limit
        rsp = os.path.join(obj_dir, "objs.rsp")
        with open(rsp, "w") as f:
            for o in objs:
                f.write(o.replace("\\", "/") + "\n")

        link_cmd = [tc["clang"], "-O3", "-flto=full", "-fno-stack-protector", "-fomit-frame-pointer", "-ffp-contract=off"]
        if target == "macos":
            link_cmd += ["-isysroot", tc["sdk"], "-Wl,-dead_strip"]
            if strip:
                link_cmd += ["-Wl,-x", "-Wl,-S"]
            link_cmd += [f"@{rsp}", "-lm", "-lpthread"]
        elif target in ("linux", "linux_arm64"):
            link_cmd += ["-fuse-ld=lld", "-Wl,--gc-sections", "-Wl,--lto-O3", f"-Wl,--threads={jobs}"]
            if strip:
                link_cmd += ["-s"]
            link_cmd += [f"@{rsp}", "-lm", "-lpthread", "-ldl"]
        elif target == "windows":
            link_cmd += tc["mflags"] + ["-fuse-ld=lld", "-Wl,--gc-sections", "-Wl,--lto-O3", f"-Wl,--threads={jobs}"]
            if strip:
                link_cmd += ["-s"]
            link_cmd += [f"@{rsp}"]
            for lf in ldflags:
                if lf not in link_cmd:
                    link_cmd.append(lf)
            for lib in ["-lws2_32", "-lbcrypt", "-lsynchronization", "-lpsapi", "-lm"]:
                if lib not in link_cmd:
                    link_cmd.append(lib)
        elif target == "wasm":
            link_cmd += [f"--sysroot={os.path.join(tc['wasi'], 'share', 'wasi-sysroot')}", "-Wl,--gc-sections", "-Wl,--stack-first", "-Wl,-z,stack-size=8388608"]
            if "-nostdlib" in ldflags:
                link_cmd += ["-nostdlib"]
            if strip:
                link_cmd += ["-Wl,--strip-all"]
            link_cmd += [f"@{rsp}"]
            if "-nostdlib" not in ldflags:
                link_cmd += ["-lm"]
        for lf in ldflags:
            if target in ("macos", "linux", "linux_arm64") and lf.startswith("-l") and lf not in link_cmd:
                link_cmd.append(lf)
        link_cmd += ["-o", out_path]

        r = subprocess.run(link_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode != 0:
            raise RuntimeError(f"clang LTO link failed:\n{r.stderr.decode('utf-8','replace')[-2500:]}")
        t1 = time.perf_counter()
        cpu_s = 0.0
        if platform.system() != "Windows":
            r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu_s = max(0.0, (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime))
        return {"wall_s": t1 - t0, "cpu_s": cpu_s, "exit": 0}
    finally:
        shutil.rmtree(obj_dir, ignore_errors=True)


def run_lir_cc(lir_cc, lir_in, out_path, target, ldflags_file, jobs, strip=True, sysroot="", extra=None):
    cmd = [lir_cc, lir_in, out_path, f"--jobs={jobs}"]
    if target == "wasm":
        cmd += ["--target=wasm", "--arch=wasm32"]
        if sysroot:
            cmd += [f"--sysroot={sysroot}"]
    if ldflags_file and os.path.exists(ldflags_file):
        cmd += [f"--ldflags={ldflags_file}"]
    if not strip:
        cmd += ["--no-strip"]
    if extra:
        cmd += list(extra)
    res = measure_proc(cmd)
    if res["exit"] != 0:
        raise RuntimeError(f"lir-cc failed (exit {res['exit']}): {res['stderr']}")
    return res


def text_size_bytes(tc, path):
    target = tc["target"]
    try:
        if target == "macos":
            out = subprocess.check_output(["size", "-m", path], text=True)
            m = re.search(r"Section __text:\s*(\d+)", out)
            if m:
                return int(m.group(1))
        elif target == "wasm":
            out = subprocess.check_output([tc["objdump"], "-h", path], text=True)
            for l in out.splitlines():
                parts = l.split()
                if len(parts) >= 3 and parts[1] == "CODE":
                    return int(parts[2], 16)
        else:
            out = subprocess.check_output([tc["objdump"], "-h", path], text=True)
            total = 0
            for l in out.splitlines():
                parts = l.split()
                if len(parts) >= 3 and parts[1].startswith(".text"):
                    total += int(parts[2], 16)
            return total
    except Exception:
        pass
    return 0


def disasm_stats(tc, path):
    target = tc["target"]
    if target == "wasm":
        return {"text_bytes": text_size_bytes(tc, path), "file_bytes": os.path.getsize(path)}
    try:
        cmd = [tc["objdump"], "-d", "--no-show-raw-insn", path] if "llvm-objdump" in tc["objdump"] else [tc["objdump"], "-d", path]
        p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors="replace")
        insts = spills = nops = calls = 0
        is_x64 = target in ("linux", "windows")
        for line in p.stdout:
            if "\t" not in line:
                continue
            parts = line.split("\t")
            ins = parts[-1].strip() if len(parts) >= 2 else ""
            if not ins or ins.endswith(":"):
                continue
            insts += 1
            op = ins.split()[0]
            if op in ("nop", "nopw", "nopl", "int3", "udf", "hint"):
                nops += 1
            elif op in ("call", "callq", "bl", "blr"):
                calls += 1
            if is_x64:
                if ("rsp" in ins or "rbp" in ins) and "[" in ins or "(%rsp)" in ins or "(%rbp)" in ins:
                    if op.startswith(("mov", "vmov")):
                        spills += 1
            else:
                if "[sp" in ins or "[x29" in ins:
                    if op in ("ldr", "str", "ldp", "stp", "ldur", "stur"):
                        spills += 1
        p.wait()
        return {
            "file_bytes": os.path.getsize(path),
            "text_bytes": text_size_bytes(tc, path),
            "insts": insts,
            "spills": spills,
            "nops": nops,
            "calls": calls,
        }
    except Exception as e:
        return {"file_bytes": os.path.getsize(path), "text_bytes": text_size_bytes(tc, path), "err": str(e)}


def prepare(target, bundle_dir):
    tc = toolchain_for(target)
    model, ncpu = cpu_info()
    print(f"[prepare] target={target} cpu={model} ncpu={ncpu} clang={tc['clang_ver']}", flush=True)
    os.makedirs(bundle_dir, exist_ok=True)
    work = tempfile.mkdtemp(prefix=f"exp_prep_{target}_")
    binext = tc["binext"]
    superc = os.path.join(REPO, f"super-c{binext}")
    assert os.path.exists(superc), f"missing {superc}"

    # 1. Build llvm2lir (native host C++ tool)
    llvm2lir = os.path.join(work, f"llvm2lir{binext}")
    cxx_cmd = [tc["clangxx"], "-O2", "-std=c++20", os.path.join(EXP_DIR, "llvm2lir.cpp"), "-o", llvm2lir]
    if target == "macos":
        cxx_cmd += ["-isysroot", tc["sdk"]]
    elif target == "windows":
        cxx_cmd = [tc["clangxx"], "-O2", "-std=c++20", "-static"] + tc["mflags"] + [os.path.join(EXP_DIR, "llvm2lir.cpp"), "-o", llvm2lir]
    subprocess.run(cxx_cmd, check=True)
    print(f"[prepare] built llvm2lir", flush=True)

    # 2. Build lir-cc (host binary, links against host or wasm)
    bt_orig = open(os.path.join(REPO, "build.toml")).read()
    src_dst = os.path.join(REPO, "src", "exp_lir_cc.spc")
    lir_out_dir = os.path.join(work, "lir_cc_build")
    try:
        shutil.copy2(os.path.join(EXP_DIR, "exp_lir_cc.spc"), src_dst)
        open(os.path.join(REPO, "build.toml"), "w").write('bin = "lir-cc"\nroot = "src/exp_lir_cc.spc"\nstd_internals = true\n')
        subprocess.run([superc, "build", "--profile=release", "--no-lint", f"--out-dir={lir_out_dir}"], cwd=REPO, check=True)
    finally:
        open(os.path.join(REPO, "build.toml"), "w").write(bt_orig)
        if os.path.exists(src_dst):
            os.remove(src_dst)
    lir_cc = os.path.join(bundle_dir, f"lir-cc{binext}")
    shutil.copy2(os.path.join(lir_out_dir, "release", f"lir-cc{binext}"), lir_cc)
    print(f"[prepare] built lir-cc ({os.path.getsize(lir_cc)} B)", flush=True)

    # 3. Build native-ref release binary
    ref_dir = os.path.join(work, "ref_build")
    env = os.environ.copy()
    env.pop("SC_STD_DIR", None)
    env["SC_NO_CACHE"] = "1"
    env["SC_NO_EMIT_CACHE"] = "1"
    env["SC_NO_TU_CACHE"] = "1"
    if target == "wasm":
        native_ref = os.path.join(bundle_dir, "native-ref.wasm")
        subprocess.run([superc, "build", "--target=wasm", "--profile=release", "--no-lint", f"--out-dir={ref_dir}", "-o", native_ref], cwd=REPO, env=env, check=True)
    else:
        subprocess.run([superc, "release", "--no-lint", f"--out-dir={ref_dir}"], cwd=REPO, env=env, check=True)
        native_ref = os.path.join(bundle_dir, f"native-ref{binext}")
        shutil.copy2(os.path.join(ref_dir, "release", f"super-c{binext}"), native_ref)
    print(f"[prepare] built native-ref ({os.path.getsize(native_ref)} B)", flush=True)

    # 4. Emit C for Super-C itself (--emit-c --profile=release)
    emit_dir = os.path.join(work, "emit_c")
    emit_cmd = [superc, "build", "--emit-c", "--profile=release", "--no-lint", f"--out-dir={emit_dir}"]
    if target == "wasm":
        emit_cmd += ["--target=wasm"]
    subprocess.run(emit_cmd, cwd=REPO, env=env, check=True)
    raw_dir = os.path.join(emit_dir, "release", "raw")
    units = [l.strip() for l in open(os.path.join(raw_dir, "__units")) if l.strip()]
    nb_path = os.path.join(raw_dir, "__units_nobuiltin")
    nb_units = [l.strip() for l in open(nb_path) if l.strip()] if os.path.exists(nb_path) else []
    cflags = read_shell_tokens(os.path.join(raw_dir, "__cflags"))
    ldflags = read_shell_tokens(os.path.join(raw_dir, "__ldflags"))
    ldflags_file = os.path.join(bundle_dir, "ldflags.txt")
    open(ldflags_file, "w").write("\n".join(ldflags) + ("\n" if ldflags else ""))
    print(f"[prepare] emitted {len(units)} C units (+{len(nb_units)} nobuiltin), {len(cflags)} cflags, ldflags={ldflags}", flush=True)

    # 5. Compile u*.c -> unoptimized .ll (no LLVM optimization passes, no optnone/noinline/ssp, with TBAA + inlinehint!)
    ll_dir = os.path.join(work, "ll")
    os.makedirs(ll_dir, exist_ok=True)
    c2ll = [
        tc["clang"],
        "-O3", "-Xclang", "-disable-llvm-passes",
        "-fno-stack-protector", "-fomit-frame-pointer",
        "-S", "-emit-llvm", "-Wno-everything",
    ]
    if target == "macos":
        c2ll += ["-isysroot", tc["sdk"]]
    elif target == "windows":
        c2ll += tc["mflags"] + ["-D__USE_MINGW_ANSI_STDIO=0"]
    elif target == "wasm":
        c2ll += [f"--sysroot={os.path.join(tc['wasi'], 'share', 'wasi-sysroot')}"]
    skip_next = False
    for cf in cflags:
        if skip_next:
            skip_next = False
            continue
        if cf in ("-O0", "-O1", "-O2", "-O3", "-Os", "-Oz") or cf.startswith(("-flto", "-g", "-Werror")):
            continue
        if cf == "--sysroot" or cf.startswith("--sysroot="):
            if cf == "--sysroot":
                skip_next = True
            continue
        c2ll.append(cf)

    def emit_ll(item):
        u, is_nb = item
        src_c = os.path.join(raw_dir, u)
        flat = u.replace("\\", "/").replace("/", "__")
        base = flat[:-2] if flat.endswith(".c") else flat
        if is_nb:
            base = "__nb__" + base
        dst_ll = os.path.join(ll_dir, f"{base}.ll")
        cmd = c2ll + (["-fno-builtin"] if is_nb else []) + [src_c, "-o", dst_ll]
        r = subprocess.run(cmd, cwd=raw_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode != 0:
            raise RuntimeError(f"clang -emit-llvm {u} failed:\n{r.stderr.decode('utf-8','replace')[-1500:]}")
        return dst_ll

    all_units = [(u, False) for u in units] + [(u, True) for u in nb_units]
    with concurrent.futures.ThreadPoolExecutor(max_workers=ncpu) as ex:
        ll_files = sorted(list(ex.map(emit_ll, all_units)))
    print(f"[prepare] generated {len(ll_files)} unoptimized .ll files", flush=True)

    # 6. Link .ll -> compiler.ll -> llvm2lir -> compiler.lir -> verify!
    compiler_ll = os.path.join(work, "compiler.ll")
    ll_rsp = os.path.join(work, "ll_list.rsp")
    open(ll_rsp, "w").write("\n".join(os.path.basename(f) for f in ll_files) + "\n")
    r = subprocess.run(
        [tc["llvm_link"], "-S", f"@{ll_rsp}", "-o", compiler_ll],
        cwd=ll_dir,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if r.returncode != 0:
        raise RuntimeError(f"llvm-link failed:\n{r.stderr.decode('utf-8','replace')[-2000:]}")
    print(f"[prepare] llvm-link -> compiler.ll ({os.path.getsize(compiler_ll)//1024//1024} MiB)", flush=True)

    compiler_lir = os.path.join(work, "compiler.lir")
    l2l_cmd = [llvm2lir, "--expect"] + (["--ptr=4"] if target == "wasm" else ["--ptr=8"]) + [compiler_ll, compiler_lir]
    r = subprocess.run(l2l_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode != 0:
        intrins = sorted(set(re.findall(r"@(llvm\.[A-Za-z0-9_.$]+)", open(compiler_ll, errors="ignore").read())))
        print(f"[prepare] all @llvm.* intrinsics in compiler.ll ({len(intrins)}): {intrins}", flush=True)
        raise RuntimeError(f"llvm2lir failed (rc={r.returncode}):\n{r.stderr.decode('utf-8','replace')[-2500:]}")
    print(f"[prepare] {r.stderr.decode('utf-8','replace').strip()}", flush=True)

    # Verify LIR
    r = subprocess.run([lir_cc, "--verify", compiler_lir], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    verr = r.stderr.decode("utf-8", "replace").strip()
    print(f"[prepare] lir-cc --verify: {verr}", flush=True)
    if r.returncode != 0:
        m = re.search(r"parse error:\s*(\d+):", verr)
        if m:
            ln = int(m.group(1))
            with open(compiler_lir, errors="replace") as lf:
                for idx, line in enumerate(lf, 1):
                    if ln - 3 <= idx <= ln + 2:
                        print(f"  L{idx}: {line.rstrip()}", flush=True)
        raise RuntimeError("lir-cc --verify failed")

    # Fast bisect mode: skip Stage 1 clang LTO / lir-cc and bisect a specific .ll unit directly!
    bisect_unit = os.environ.get("EXP_BISECT_UNIT", "")
    if bisect_unit and target == "linux":
        print(f"[fast-bisect] targeting unit={bisect_unit}", flush=True)
        cobj_dir = os.path.join(work, "bisect_clang_objs")
        os.makedirs(cobj_dir, exist_ok=True)
        clang_objs = [os.path.join(cobj_dir, f"u{i}.o") for i in range(len(ll_files))]
        def _cc_one_f(idx):
            subprocess.run([tc["clang"], "-O1", "-c", "-Wno-override-module", ll_files[idx], "-o", clang_objs[idx]], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        with concurrent.futures.ThreadPoolExecutor(max_workers=ncpu) as ex:
            list(ex.map(_cc_one_f, range(len(ll_files))))
        culprit = next(i for i, f in enumerate(ll_files) if os.path.basename(f) == bisect_unit)
        ll_txt = open(ll_files[culprit]).read()
        lines = ll_txt.splitlines(keepends=True)
        defs = []
        i = 0
        while i < len(lines):
            if lines[i].startswith("define "):
                m_fn = re.search(r"@([^\s(]+)\(", lines[i])
                fn_name = m_fn.group(1) if m_fn else f"fn_{i}"
                st = i
                i += 1
                while i < len(lines) and lines[i].rstrip() != "}":
                    i += 1
                defs.append((fn_name, st, i + 1))
            i += 1
        print(f"[fast-bisect] {bisect_unit} has {len(defs)} defs", flush=True)
        san_env = env.copy()
        san_env["SC_STD_DIR"] = os.path.join(REPO, "std")
        def _make_split(keep_idxs, out_path):
            keep_set = set(keep_idxs)
            out_l = []
            cur_def = 0
            idx = 0
            while idx < len(lines):
                if cur_def < len(defs) and idx == defs[cur_def][1]:
                    nm, st, en = defs[cur_def]
                    if cur_def in keep_set:
                        hdr = re.sub(r"^(define\s+)(internal|private)\s+", r"\1", lines[st])
                        out_l.append(hdr)
                        out_l.extend(lines[st + 1:en])
                    else:
                        hdr = lines[st]
                        hdr = re.sub(r"^define\s+", "declare ", hdr)
                        hdr = re.sub(r"\b(internal|private|dso_local|linkonce_odr|weak_odr|available_externally|hidden)\s+", "", hdr)
                        hdr = re.sub(r"\s*#\d+\s*\{\s*$", "\n", hdr)
                        hdr = re.sub(r"\s*\{\s*$", "\n", hdr)
                        out_l.append(hdr)
                    idx = en
                    cur_def += 1
                else:
                    out_l.append(lines[idx])
                    idx += 1
            open(out_path, "w").writelines(out_l)
        bstep = [0]
        def _test_fns(lir_fn_idxs):
            bstep[0] += 1
            sd = os.path.join(work, f"fb_{bstep[0]}")
            os.makedirs(sd, exist_ok=True)
            lir_fset = set(lir_fn_idxs)
            clang_fset = [k for k in range(len(defs)) if k not in lir_fset]
            c_ll = os.path.join(sd, "c.ll")
            l_ll = os.path.join(sd, "l.ll")
            _make_split(clang_fset, c_ll)
            _make_split(list(lir_fset), l_ll)
            c_obj = os.path.join(sd, "c.o")
            sub_lir = os.path.join(sd, "l.lir")
            sub_od = os.path.join(sd, "objs")
            os.makedirs(sub_od, exist_ok=True)
            subprocess.run([tc["clang"], "-O1", "-c", "-Wno-override-module", c_ll, "-o", c_obj], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            subprocess.run([llvm2lir, "--expect", "--ptr=8", l_ll, sub_lir], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            subprocess.run([lir_cc, sub_lir, "--no-opt", "--c-abi", f"--emit-objs={sub_od}", f"--jobs={ncpu}"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            link_objs = sorted(os.path.join(sub_od, f) for f in os.listdir(sub_od) if f.endswith(".o")) + [c_obj] + [clang_objs[k] for k in range(len(ll_files)) if k != culprit]
            lrsp = os.path.join(sd, "link.rsp")
            open(lrsp, "w").write("\n".join(link_objs) + "\n")
            tbin = os.path.join(sd, "tbin")
            lr = subprocess.run([tc["clang"], "-fuse-ld=lld", "-Wl,--allow-multiple-definition", f"@{lrsp}"] + ldflags + ["-o", tbin], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            if lr.returncode != 0:
                print(f"[fast-bisect] step {bstep[0]} LINK FAIL: {lr.stderr.decode('utf-8','replace')[-300:]}", flush=True)
                shutil.rmtree(sd, ignore_errors=True)
                return None
            tout = os.path.join(sd, "out")
            rr = subprocess.run([tbin, "release", "--no-lint", f"--jobs={ncpu}", f"--out-dir={tout}"], cwd=REPO, env=san_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            ok = (rr.returncode == 0)
            es = rr.stderr.decode("utf-8", "replace").strip().splitlines()
            print(f"[fast-bisect] step {bstep[0]} (nf={len(lir_fset)}): ok={ok} rc={rr.returncode} err={(es[0] if es else '')[:120]}", flush=True)
            shutil.rmtree(sd, ignore_errors=True)
            return ok
        flo, fhi = 0, len(defs)
        while fhi - flo > 1:
            fmid = (flo + fhi) // 2
            r = _test_fns(range(0, fmid))
            if r is False:
                fhi = fmid
            elif r is True:
                flo = fmid
            else:
                break
        fn_nm, fn_st, fn_en = defs[flo]
        print(f"[fast-bisect] CULPRIT FUNCTION #{flo}: @{fn_nm} (solo check next)", flush=True)
        solo_ok = _test_fns([flo])
        print(f"[fast-bisect] SOLO @{fn_nm}: ok={solo_ok}", flush=True)
        print("=== CULPRIT LLVM IR ===\n" + "".join(lines[fn_st:fn_en])[:8000], flush=True)
        fn_ll = os.path.join(work, "culprit_fn.ll")
        fn_lir = os.path.join(work, "culprit_fn.lir")
        fn_od = os.path.join(work, "culprit_od")
        os.makedirs(fn_od, exist_ok=True)
        _make_split([flo], fn_ll)
        subprocess.run([llvm2lir, "--expect", "--ptr=8", fn_ll, fn_lir], check=True)
        lir_txt = open(fn_lir).read()
        m_lf = re.search(rf"(^fn @{re.escape(fn_nm)}\b.*?(?=^fn |\Z))", lir_txt, re.M | re.S)
        if m_lf:
            print("=== CULPRIT LIR ===\n" + m_lf.group(1)[:8000], flush=True)
        subprocess.run([lir_cc, fn_lir, "--no-opt", f"--emit-objs={fn_od}", "--jobs=1"], check=True)
        for ob in sorted(os.listdir(fn_od)):
            if ob.endswith(".o"):
                dis = subprocess.check_output([tc["objdump"], "-d", "--no-show-raw-insn", os.path.join(fn_od, ob)], text=True, errors="replace")
                print(f"=== CULPRIT DISASM ({ob}) ===\n" + dis[:8000], flush=True)
        raise RuntimeError(f"fast-bisect done: culprit=@{fn_nm}")

    # 7. Stage 1 builds (stripped + unstripped for profiling)
    out_ext = ".wasm" if target == "wasm" else binext
    out_clang = os.path.join(bundle_dir, f"out-clang{out_ext}")
    out_lir = os.path.join(bundle_dir, f"out-lir{out_ext}")
    out_clang_sym = os.path.join(bundle_dir, f"out-clang-sym{out_ext}")
    out_lir_sym = os.path.join(bundle_dir, f"out-lir-sym{out_ext}")
    wasi_sysroot = os.path.join(tc["wasi"], "share", "wasi-sysroot") if target == "wasm" else ""

    s1_clang = run_clang_lto(tc, ll_files, ldflags, out_clang, ncpu, strip=True)
    try:
        s1_lir = run_lir_cc(lir_cc, compiler_lir, out_lir, target, ldflags_file, ncpu, strip=True, sysroot=wasi_sysroot)
    except RuntimeError as e:
        if "panic:" in str(e):
            print("[prepare] diagnosing lir-cc panic via --trace-pieces...", flush=True)
            tp = subprocess.run([lir_cc, compiler_lir, out_lir, "--trace-pieces", "--jobs=1"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            tperr = tp.stderr.decode("utf-8", "replace")
            for ln in tperr.splitlines()[-15:]:
                print(f"  {ln}", flush=True)
            pm = re.findall(r"TRACE_PIECE (\d+)", tperr)
            if pm:
                pid = pm[-1]
                print(f"[prepare] tracing piece {pid} per function...", flush=True)
                tr = subprocess.run([lir_cc, compiler_lir, out_lir, f"--only-piece={pid}", "--jobs=1"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                terr = tr.stderr.decode("utf-8", "replace")
                for ln in terr.splitlines()[-25:]:
                    print(f"  {ln}", flush=True)
                fm = re.findall(r"TRACE_FN \d+ @(\S+)", terr)
                if fm and tr.returncode != 0:
                    bad_fn = fm[-1]
                    print(f"[prepare] dumping LIR for @{bad_fn}:", flush=True)
                    with open(compiler_lir, errors="replace") as lf:
                        in_fn = False
                        cnt = 0
                        for line in lf:
                            if line.startswith(f"fn @{bad_fn}") and (len(line) == len(f"fn @{bad_fn}") + 1 or line[len(f"fn @{bad_fn}")].isspace()):
                                in_fn = True
                            elif in_fn and line.startswith("fn @"):
                                break
                            if in_fn:
                                print(f"  LIR: {line.rstrip()}", flush=True)
                                cnt += 1
                                if cnt >= 150:
                                    print("  LIR: ... (truncated)", flush=True)
                                    break
            print("[prepare] checking --no-ipra...", flush=True)
            ni = subprocess.run([lir_cc, compiler_lir, out_lir, "--no-ipra", f"--jobs={ncpu}"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            print(f"[prepare] --no-ipra exit={ni.returncode} err={ni.stderr.decode('utf-8','replace')[-300:]}", flush=True)
        raise
    run_clang_lto(tc, ll_files, ldflags, out_clang_sym, ncpu, strip=False)
    run_lir_cc(lir_cc, compiler_lir, out_lir_sym, target, ldflags_file, ncpu, strip=False, sysroot=wasi_sysroot)
    print(
        f"[prepare] Stage1 par ({ncpu}c): clang={s1_clang['wall_s']:.2f}s lir={s1_lir['wall_s']:.2f}s "
        f"| sizes: clang={os.path.getsize(out_clang)} lir={os.path.getsize(out_lir)} ref={os.path.getsize(native_ref)}",
        flush=True,
    )
    if target in ("linux", "windows"):
        san_dir = os.path.join(work, "san_out")
        san_env = env.copy()
        san_env["SC_STD_DIR"] = os.path.join(REPO, "std")
        san_r = subprocess.run([out_lir_sym, "release", "--no-lint", f"--jobs={ncpu}", f"--out-dir={san_dir}"], cwd=REPO, env=san_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if san_r.returncode != 0:
            se = san_r.stderr.decode("utf-8", "replace")
            print(f"[prepare] out-lir-sym sanity failed (rc={san_r.returncode}):\nHEAD: {se[:600]}\nTAIL: {se[-1000:]}", flush=True)
            gdb = shutil.which("gdb")
            san1_dir = os.path.join(work, "san1_out")
            if gdb and target == "linux":
                gr = subprocess.run(
                    [gdb, "-batch", "-ex", "run", "-ex", "thread apply all bt 20", "--args", out_lir_sym, "release", "--no-lint", "--jobs=1", f"--out-dir={san1_dir}"],
                    cwd=REPO, env=san_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                )
                print("[prepare] gdb backtrace:\n" + gr.stdout.decode("utf-8", "replace")[-3000:], flush=True)
            for tag, flg in [("c-abi", ["--c-abi"]), ("no-opt-c-abi", ["--no-opt", "--c-abi"])]:
                alt_bin = os.path.join(work, f"out-lir-{tag}{binext}")
                alt_dir = os.path.join(work, f"san_{tag}")
                try:
                    run_lir_cc(lir_cc, compiler_lir, alt_bin, target, ldflags_file, ncpu, strip=False, sysroot=wasi_sysroot, extra=flg)
                    ar = subprocess.run([alt_bin, "release", "--no-lint", f"--jobs={ncpu}", f"--out-dir={alt_dir}"], cwd=REPO, env=san_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    ase = ar.stderr.decode("utf-8", "replace")
                    print(f"[prepare] sanity ({tag}): rc={ar.returncode}\nHEAD: {ase[:600]}\nTAIL: {ase[-800:]}", flush=True)
                    if target == "windows" and "trace: +0x" in ase:
                        # Symbolicate Windows trace RVAs via llvm-nm
                        nm_out = subprocess.check_output([tc["nm"], "-n", "--defined-only", alt_bin], text=True, errors="replace")
                        syms = []
                        for nl in nm_out.splitlines():
                            ps = nl.split()
                            if len(ps) >= 3 and ps[1] in ("T", "t"):
                                try:
                                    syms.append((int(ps[0], 16), ps[2]))
                                except ValueError:
                                    pass
                        base_addr = 0x140000000
                        ro = shutil.which("llvm-readobj") or os.path.join(os.path.dirname(tc["clang"]), "llvm-readobj.exe")
                        if os.path.exists(ro):
                            hdr = subprocess.check_output([ro, "--file-headers", alt_bin], text=True, errors="replace")
                            m_ib = re.search(r"ImageBase:\s*0x([0-9a-fA-F]+)", hdr)
                            if m_ib:
                                base_addr = int(m_ib.group(1), 16)
                        import bisect
                        addrs = [a for a, _ in syms]
                        print("[prepare] Windows no-opt symbolicated trace:", flush=True)
                        for m_tr in re.finditer(r"trace:\s*\+0x([0-9a-fA-F]+)", ase):
                            rva = int(m_tr.group(1), 16)
                            va = base_addr + rva
                            idx = bisect.bisect_right(addrs, va) - 1
                            sname = f"{syms[idx][1]}+0x{va - syms[idx][0]:x}" if idx >= 0 else "?"
                            print(f"  +0x{rva:x} -> {sname}", flush=True)
                except Exception as e:
                    print(f"[prepare] sanity ({tag}) build failed: {e}", flush=True)

            # Bisect which single .ll unit out of len(ll_files) causes out-lir (--no-opt --c-abi) to fail (Linux only: 5x faster than Windows).
            if target == "linux":
              try:
                print(f"[bisect] compiling {len(ll_files)} .ll units with clang -O1 -c...", flush=True)
                cobj_dir = os.path.join(work, "bisect_clang_objs")
                os.makedirs(cobj_dir, exist_ok=True)
                clang_objs = [os.path.join(cobj_dir, f"u{i}.o") for i in range(len(ll_files))]
                def _cc_one(idx):
                    subprocess.run([tc["clang"], "-O1", "-c", "-Wno-override-module"] + tc.get("mflags", []) + [ll_files[idx], "-o", clang_objs[idx]], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                with concurrent.futures.ThreadPoolExecutor(max_workers=ncpu) as ex:
                    list(ex.map(_cc_one, range(len(ll_files))))
                print(f"[bisect] compiled {len(clang_objs)} clang objects", flush=True)

                bstep = [0]
                def _test_subset(lir_idxs):
                    bstep[0] += 1
                    sd = os.path.join(work, f"bs_{bstep[0]}")
                    os.makedirs(sd, exist_ok=True)
                    lir_set = set(lir_idxs)
                    link_objs = []
                    if lir_set:
                        sub_ll = os.path.join(sd, "sub.ll")
                        sub_lir = os.path.join(sd, "sub.lir")
                        sub_od = os.path.join(sd, "objs")
                        os.makedirs(sub_od, exist_ok=True)
                        sub_rsp = os.path.join(sd, "sub.rsp")
                        open(sub_rsp, "w").write("\n".join(ll_files[i].replace("\\", "/") for i in sorted(lir_set)) + "\n")
                        subprocess.run([tc["llvm_link"], "-S", f"@{sub_rsp}", "-o", sub_ll], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                        subprocess.run([llvm2lir, "--expect", "--ptr=8", sub_ll, sub_lir], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                        subprocess.run([lir_cc, sub_lir, "--no-opt", "--c-abi", f"--emit-objs={sub_od}", f"--jobs={ncpu}"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                        link_objs.extend(sorted(os.path.join(sub_od, f) for f in os.listdir(sub_od) if f.endswith(".o")))
                    for i in range(len(ll_files)):
                        if i not in lir_set:
                            link_objs.append(clang_objs[i])
                    tbin = os.path.join(sd, f"tbin{binext}")
                    lrsp = os.path.join(sd, "link.rsp")
                    open(lrsp, "w").write("\n".join(p.replace("\\", "/") for p in link_objs) + "\n")
                    lcmd = [tc["clang"], "-fuse-ld=lld", "-Wl,--allow-multiple-definition"] + tc.get("mflags", []) + [f"@{lrsp}"] + ldflags + ["-o", tbin]
                    lr = subprocess.run(lcmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    if lr.returncode != 0:
                        print(f"[bisect] step {bstep[0]} (n_lir={len(lir_set)}) LINK FAILED: {lr.stderr.decode('utf-8','replace')[-400:]}", flush=True)
                        return None
                    tout = os.path.join(sd, "out")
                    rr = subprocess.run([tbin, "release", "--no-lint", f"--jobs={ncpu}", f"--out-dir={tout}"], cwd=REPO, env=san_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    ok = (rr.returncode == 0)
                    err_s = rr.stderr.decode("utf-8", "replace").strip().splitlines()
                    first_err = err_s[0] if err_s else ""
                    print(f"[bisect] step {bstep[0]} (n_lir={len(lir_set)}): ok={ok} rc={rr.returncode} err={first_err[:120]}", flush=True)
                    shutil.rmtree(sd, ignore_errors=True)
                    return ok

                ok0 = _test_subset([])
                ok_all = _test_subset(range(len(ll_files)))
                if ok0 is True and ok_all is False:
                    lo, hi = 0, len(ll_files)
                    while hi - lo > 1:
                        mid = (lo + hi) // 2
                        r = _test_subset(range(0, mid))
                        if r is False:
                            hi = mid
                        elif r is True:
                            lo = mid
                        else:
                            break
                    culprit = lo
                    print(f"[bisect] CULPRIT UNIT index={culprit}: {os.path.basename(ll_files[culprit])}", flush=True)
                    solo = _test_subset([culprit])
                    print(f"[bisect] SOLO test [{os.path.basename(ll_files[culprit])}]: ok={solo}", flush=True)
                    # Now bisect functions inside culprit .ll if solo fails!
                    if solo is False:
                        ll_txt = open(ll_files[culprit]).read()
                        # Split into header/non-def lines and list of (name, start, end) define blocks
                        defs = []
                        lines = ll_txt.splitlines(keepends=True)
                        i = 0
                        while i < len(lines):
                            if lines[i].startswith("define "):
                                m_fn = re.search(r"@([^\s(]+)\(", lines[i])
                                fn_name = m_fn.group(1) if m_fn else f"fn_{i}"
                                st = i
                                i += 1
                                while i < len(lines) and lines[i].rstrip() != "}":
                                    i += 1
                                defs.append((fn_name, st, i + 1))
                            i += 1
                        print(f"[bisect] culprit unit has {len(defs)} functions; bisecting function...", flush=True)
                        def _make_split_ll(keep_idxs, out_path):
                            keep_set = set(keep_idxs)
                            out_l = []
                            cur_def = 0
                            idx = 0
                            while idx < len(lines):
                                if cur_def < len(defs) and idx == defs[cur_def][1]:
                                    nm, st, en = defs[cur_def]
                                    if cur_def in keep_set:
                                        hdr = re.sub(r"^(define\s+)(internal|private)\s+", r"\1", lines[st])
                                        out_l.append(hdr)
                                        out_l.extend(lines[st + 1:en])
                                    else:
                                        hdr = lines[st]
                                        hdr = re.sub(r"^define\s+", "declare ", hdr)
                                        hdr = re.sub(r"\b(internal|private|dso_local|linkonce_odr|weak_odr|available_externally|hidden)\s+", "", hdr)
                                        hdr = re.sub(r"\s*#\d+\s*\{\s*$", "\n", hdr)
                                        hdr = re.sub(r"\s*\{\s*$", "\n", hdr)
                                        out_l.append(hdr)
                                    idx = en
                                    cur_def += 1
                                else:
                                    l = lines[idx]
                                    if keep_idxs != "CLANG_SIDE" and re.match(r"^@[^\s=]+\s*=\s*(internal|private)\b", l):
                                        pass
                                    out_l.append(l)
                                    idx += 1
                            open(out_path, "w").writelines(out_l)
                        def _test_fn_subset(lir_fn_idxs):
                            bstep[0] += 1
                            sd = os.path.join(work, f"bsfn_{bstep[0]}")
                            os.makedirs(sd, exist_ok=True)
                            lir_fset = set(lir_fn_idxs)
                            clang_fset = [k for k in range(len(defs)) if k not in lir_fset]
                            c_ll = os.path.join(sd, "c_part.ll")
                            l_ll = os.path.join(sd, "l_part.ll")
                            _make_split_ll(clang_fset, c_ll)
                            _make_split_ll(list(lir_fset), l_ll)
                            c_obj = os.path.join(sd, "c_part.o")
                            sub_lir = os.path.join(sd, "l_part.lir")
                            sub_od = os.path.join(sd, "objs")
                            os.makedirs(sub_od, exist_ok=True)
                            subprocess.run([tc["clang"], "-O1", "-c", "-Wno-override-module"] + tc.get("mflags", []) + [c_ll, "-o", c_obj], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                            subprocess.run([llvm2lir, "--expect", "--ptr=8", l_ll, sub_lir], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                            subprocess.run([lir_cc, sub_lir, "--no-opt", "--c-abi", f"--emit-objs={sub_od}", f"--jobs={ncpu}"], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                            link_objs = sorted(os.path.join(sub_od, f) for f in os.listdir(sub_od) if f.endswith(".o"))
                            link_objs.append(c_obj)
                            for i2 in range(len(ll_files)):
                                if i2 != culprit:
                                    link_objs.append(clang_objs[i2])
                            tbin = os.path.join(sd, f"tbin{binext}")
                            lrsp = os.path.join(sd, "link.rsp")
                            open(lrsp, "w").write("\n".join(p.replace("\\", "/") for p in link_objs) + "\n")
                            lr = subprocess.run([tc["clang"], "-fuse-ld=lld", "-Wl,--allow-multiple-definition"] + tc.get("mflags", []) + [f"@{lrsp}"] + ldflags + ["-o", tbin], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                            if lr.returncode != 0:
                                print(f"[bisect-fn] step {bstep[0]} (nf={len(lir_fset)}) LINK FAILED: {lr.stderr.decode('utf-8','replace')[-300:]}", flush=True)
                                shutil.rmtree(sd, ignore_errors=True)
                                return None
                            tout = os.path.join(sd, "out")
                            rr = subprocess.run([tbin, "release", "--no-lint", f"--jobs={ncpu}", f"--out-dir={tout}"], cwd=REPO, env=san_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                            ok = (rr.returncode == 0)
                            print(f"[bisect-fn] step {bstep[0]} (nf={len(lir_fset)}): ok={ok} rc={rr.returncode}", flush=True)
                            shutil.rmtree(sd, ignore_errors=True)
                            return ok
                        flo, fhi = 0, len(defs)
                        while fhi - flo > 1:
                            fmid = (flo + fhi) // 2
                            r = _test_fn_subset(range(0, fmid))
                            if r is False:
                                fhi = fmid
                            elif r is True:
                                flo = fmid
                            else:
                                break
                        fn_nm, fn_st, fn_en = defs[flo]
                        print(f"[bisect-fn] CULPRIT FUNCTION #{flo}: @{fn_nm} (lines {fn_st}..{fn_en})", flush=True)
                        print("=== CULPRIT LLVM IR ===\n" + "".join(lines[fn_st:fn_en])[:6000], flush=True)
                        # Dump its LIR too!
                        fn_ll = os.path.join(work, "culprit_fn.ll")
                        fn_lir = os.path.join(work, "culprit_fn.lir")
                        _make_split_ll([flo], fn_ll)
                        subprocess.run([llvm2lir, "--expect", "--ptr=8", fn_ll, fn_lir], check=True)
                        lir_txt = open(fn_lir).read()
                        m_lf = re.search(rf"(^fn @{re.escape(fn_nm)}\b.*?(?=^fn |\Z))", lir_txt, re.M | re.S)
                        if m_lf:
                            print("=== CULPRIT LIR ===\n" + m_lf.group(1)[:6000], flush=True)
                        fn_od = os.path.join(work, "culprit_objs")
                        os.makedirs(fn_od, exist_ok=True)
                        subprocess.run([lir_cc, fn_lir, "--no-opt", "--c-abi", f"--emit-objs={fn_od}", f"--jobs={ncpu}"], check=True)
                        fn_os = sorted(os.path.join(fn_od, f) for f in os.listdir(fn_od) if f.endswith(".o"))
                        if fn_os and tc.get("objdump"):
                            da = subprocess.check_output([tc["objdump"], "-d", "--no-show-raw-insn", f"--disassemble-symbols={fn_nm}"] + fn_os, text=True, errors="replace")
                            print("=== CULPRIT LIR DISASM ===\n" + da[:6000], flush=True)
              except Exception as be:
                import traceback
                print(f"[bisect] exception: {be}\n{traceback.format_exc()}", flush=True)
            raise RuntimeError(f"out-lir-sym failed Stage 2 sanity check on {target}")
        shutil.rmtree(san_dir, ignore_errors=True)

    # 8. Build helper profiler binary if Linux, Wasm (runs on Linux host), or Windows
    if target in ("linux", "linux_arm64", "wasm"):
        prof_so = os.path.join(bundle_dir, "prof_linux.so")
        host_cc = find_exe(["gcc", "cc", "clang"]) if target == "wasm" else tc["clang"]
        subprocess.run([host_cc, "-O2", "-shared", "-fPIC", os.path.join(EXP_DIR, "prof_linux.c"), "-o", prof_so, "-ldl"], check=True)
    elif target == "windows":
        prof_exe = os.path.join(bundle_dir, "prof_win.exe")
        subprocess.run([tc["clang"], "-O2"] + tc["mflags"] + [os.path.join(EXP_DIR, "prof_win.c"), "-o", prof_exe, "-lpsapi"], check=True)

    # 9. Bundle super-c + compressed IR (ll.tar.gz + compiler.lir.gz) so all 7 slots can time Stage 1 too
    shutil.copy2(superc, os.path.join(bundle_dir, f"super-c{binext}"))
    with open(compiler_lir, "rb") as fin, gzip.open(os.path.join(bundle_dir, "compiler.lir.gz"), "wb", compresslevel=3) as fout:
        shutil.copyfileobj(fin, fout)
    if os.path.exists(compiler_lir + ".asm"):
        shutil.copy2(compiler_lir + ".asm", os.path.join(bundle_dir, "compiler.lir.asm"))
    with tarfile.open(os.path.join(bundle_dir, "ll.tar.gz"), "w:gz", compresslevel=3) as tar:
        for f in ll_files:
            tar.add(f, arcname=os.path.basename(f))

    meta = {
        "target": target,
        "clang_ver": tc["clang_ver"],
        "prep_cpu": model,
        "prep_ncpu": ncpu,
        "s1_prep_clang_wall": s1_clang["wall_s"],
        "s1_prep_lir_wall": s1_lir["wall_s"],
        "disasm_clang": disasm_stats(tc, out_clang),
        "disasm_lir": disasm_stats(tc, out_lir),
        "disasm_ref": disasm_stats(tc, native_ref),
    }
    open(os.path.join(bundle_dir, "meta.json"), "w").write(json.dumps(meta, indent=2))
    print("EXP_META " + json.dumps(meta), flush=True)
    shutil.rmtree(work, ignore_errors=True)


def load_nm_symbols(tc, bin_path, target):
    """Return sorted (addrs, names, sizes) of defined text symbols relative to load base / RVA."""
    image_base = 0
    if target == "windows":
        try:
            out = subprocess.check_output([tc["objdump"], "-p", bin_path], text=True, stderr=subprocess.DEVNULL)
            m = re.search(r"ImageBase\s+([0-9a-fA-F]+)", out)
            if m:
                image_base = int(m.group(1), 16)
        except Exception:
            image_base = 0x140000000
    cmd = [tc["nm"], "-n", "--defined-only", bin_path]
    out = subprocess.check_output(cmd, text=True, stderr=subprocess.DEVNULL)
    syms = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in ("T", "t", "W", "w"):
            try:
                addr = int(parts[0], 16) - image_base
                if addr >= 0:
                    syms.append((addr, parts[2]))
            except ValueError:
                pass
    syms.sort()
    addrs = [a for a, _ in syms]
    names = [n for _, n in syms]
    sizes = {}
    for i in range(len(syms)):
        sz = (syms[i + 1][0] - syms[i][0]) if i + 1 < len(syms) else 0
        if syms[i][1] not in sizes or sz > sizes[syms[i][1]]:
            sizes[syms[i][1]] = sz
    return addrs, names, sizes


def symbolize_pc_file(tc, bin_path, target, sample_file):
    addrs, names, sizes = load_nm_symbols(tc, bin_path, target)
    counts = {}
    total_all = total_in = 0
    for line in open(sample_file):
        if line.startswith("TOTAL "):
            ps = line.split()
            total_all, total_in = int(ps[1]), int(ps[2])
            continue
        pc = int(line.strip(), 16)
        idx = bisect.bisect_right(addrs, pc) - 1
        nm = names[idx] if idx >= 0 else "<unknown>"
        counts[nm] = counts.get(nm, 0) + 1
    return total_all, total_in, counts, sizes


def parse_firefox_profile(prof_path, nm_addrs=None, nm_names=None, bin_name=None, strip_us=False):
    """Parse samply (prof.json.gz + .syms.json) or wasmtime --profile=guest JSON."""
    opener = gzip.open if prof_path.endswith(".gz") else open
    with opener(prof_path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    libs = data.get("libs", [])
    bin_lib_idxs = set()
    if bin_name:
        for idx, lib in enumerate(libs):
            ln = lib.get("name", "") or os.path.basename(lib.get("path", ""))
            if ln == bin_name:
                bin_lib_idxs.add(idx)
    sym_map = {}
    syms_path = prof_path.replace(".json.gz", ".json.syms.json")
    if os.path.exists(syms_path):
        sd = json.load(open(syms_path))
        strs = sd.get("string_table", [])
        for lib in sd.get("data", []):
            for st in lib.get("symbol_table", []):
                sym_map[st["rva"]] = strs[st["symbol"]] if st["symbol"] < len(strs) else f"0x{st['rva']:x}"
    vm_base = 0
    if nm_addrs:
        vm_base = nm_addrs[0] & ~0xFFFFFFFF
    counts = {}
    total = 0
    for th in data.get("threads", []):
        stbl = th.get("stringArray", th.get("stringTable", []))
        ftbl = th.get("frameTable", {})
        ft_func = ftbl.get("func", [])
        ft_addr = ftbl.get("address", [])
        functbl = th.get("funcTable", {})
        func_names = functbl.get("name", [])
        func_res = functbl.get("resource", [])
        restbl = th.get("resourceTable", {})
        res_lib = restbl.get("lib", [])
        stacktbl = th.get("stackTable", {})
        stack_frame = stacktbl.get("frame", [])
        samples = th.get("samples", {})
        s_stacks = samples.get("stack", [])
        s_weights = samples.get("weight", None)
        for i, st_idx in enumerate(s_stacks):
            w = s_weights[i] if (s_weights and s_weights[i] is not None) else 1
            total += w
            if st_idx is None:
                continue
            fr = stack_frame[st_idx]
            fn_name = "<unknown>"
            fi = ft_func[fr] if fr < len(ft_func) else -1
            in_target = False
            if bin_lib_idxs and fi >= 0 and fi < len(func_res):
                ri = func_res[fi]
                if ri is not None and ri >= 0 and ri < len(res_lib) and res_lib[ri] in bin_lib_idxs:
                    in_target = True
            rva = ft_addr[fr] if (fr < len(ft_addr) and ft_addr[fr] is not None and ft_addr[fr] >= 0) else None
            if in_target and nm_addrs and rva is not None:
                idx = bisect.bisect_right(nm_addrs, vm_base + rva) - 1
                if idx >= 0:
                    fn_name = nm_names[idx]
            elif rva is not None and rva in sym_map:
                fn_name = sym_map[rva]
            elif fi >= 0 and fi < len(func_names) and func_names[fi] < len(stbl):
                fn_name = stbl[func_names[fi]]
                if fn_name.startswith("0x") and nm_addrs and (in_target or not bin_lib_idxs):
                    try:
                        rv = int(fn_name, 16)
                        idx = bisect.bisect_right(nm_addrs, vm_base + rv) - 1
                        if idx >= 0:
                            fn_name = nm_names[idx]
                    except ValueError:
                        pass
            if strip_us and fn_name.startswith("_") and not fn_name.startswith("__sc_"):
                fn_name = fn_name[1:]
            counts[fn_name] = counts.get(fn_name, 0) + w
    return total, counts


def profile_pair(tc, target, bundle_dir, clang_sym, lir_sym, work):
    """Profile out-clang-sym vs out-lir-sym (--jobs=1) and print top 25 hot-function deltas."""
    print(f"\n=== PROFILE ({target}): out-clang-sym vs out-lir-sym ===", flush=True)
    env_base = os.environ.copy()
    env_base.pop("SC_STD_DIR", None)
    env_base["SC_NO_CACHE"] = "1"
    env_base["SC_NO_EMIT_CACHE"] = "1"
    env_base["SC_NO_TU_CACHE"] = "1"

    prof_res = {}
    for label, bin_p in [("clang", clang_sym), ("lir", lir_sym)]:
        od = os.path.join(work, f"prof_out_{label}")
        shutil.rmtree(od, ignore_errors=True)
        if target == "wasm":
            cw = os.path.join(work, f"prof_{label}.cwasm")
            subprocess.run([tc["wasmtime"], "compile", bin_p, "-o", cw], check=True)
            pf = os.path.join(work, f"prof_{label}.txt")
            wasi_sdk = tc["wasi"]
            superc = os.path.join(bundle_dir, "super-c")
            prof_so = os.path.join(bundle_dir, "prof_linux.so")
            wrap_sh = os.path.join(work, f"prof_wasm_{label}.sh")
            with open(wrap_sh, "w") as wf:
                wf.write(
                    "#!/bin/sh\n"
                    f"LD_PRELOAD={shlex.quote(prof_so)} SC_PROF_OUT={shlex.quote(pf)} SC_PROF_RAW=1 "
                    f"exec {shlex.quote(tc['wasmtime'])} run --allow-precompiled --profile=perfmap "
                    f"--dir=/ --env WASI_SDK_PATH={shlex.quote(wasi_sdk)} "
                    f"--argv0 {shlex.quote(os.path.join(REPO, 'super-c.wasm'))} -- {shlex.quote(cw)} \"$@\"\n"
                )
            os.chmod(wrap_sh, 0o755)
            cmd = [
                superc, "build", "--target=wasm", "--profile=release", "--no-lint", "--jobs=1",
                f"--transpiler={wrap_sh}", f"--out-dir={od}", "-o", os.path.join(od, "out.wasm"),
            ]
            t0 = time.perf_counter()
            r = subprocess.run(cmd, cwd=REPO, env=env_base, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            dt = time.perf_counter() - t0
            if r.returncode != 0 or not os.path.exists(pf):
                print(f"[profile] wasm {label} failed (rc={r.returncode}): {r.stderr.decode('utf-8','replace')[-500:]}", flush=True)
                continue
            tot_all = 0
            pid = None
            pcs = []
            for pl in open(pf):
                if pl.startswith("TOTAL "):
                    tot_all = int(pl.split()[1])
                elif pl.startswith("PID "):
                    pid = int(pl.split()[1])
                else:
                    pcs.append(int(pl.strip(), 16))
            pmap = f"/tmp/perf-{pid}.map" if pid else ""
            ranges = []
            if pmap and os.path.exists(pmap):
                for ml in open(pmap, errors="replace"):
                    ps = ml.strip().split(None, 2)
                    if len(ps) == 3:
                        try:
                            st = int(ps[0], 16)
                            sz = int(ps[1], 16)
                            nm = ps[2]
                            # Strip wasmtime prefix "wasm[0]::function[N]::"
                            if "::" in nm:
                                nm = nm.rsplit("::", 1)[-1]
                            ranges.append((st, st + sz, nm))
                        except ValueError:
                            pass
                ranges.sort()
            r_starts = [x[0] for x in ranges]
            cnts = {}
            tot_in = 0
            for pc in pcs:
                idx = bisect.bisect_right(r_starts, pc) - 1
                if idx >= 0 and pc < ranges[idx][1]:
                    nm = ranges[idx][2]
                    cnts[nm] = cnts.get(nm, 0) + 1
                    tot_in += 1
            prof_res[label] = {"wall_s": dt, "total": max(tot_all, 1), "in_bin": tot_in, "counts": cnts, "sizes": {}}
        elif target in ("linux", "linux_arm64"):
            pf = os.path.join(work, f"prof_{label}.txt")
            env = env_base.copy()
            env["LD_PRELOAD"] = os.path.join(bundle_dir, "prof_linux.so")
            env["SC_PROF_OUT"] = pf
            t0 = time.perf_counter()
            r = subprocess.run([bin_p, "release", "--jobs=1", f"--out-dir={od}"], cwd=REPO, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            dt = time.perf_counter() - t0
            if r.returncode != 0 or not os.path.exists(pf):
                print(f"[profile] linux {label} failed (rc={r.returncode}): {r.stderr.decode('utf-8','replace')[-400:]}", flush=True)
                continue
            tot_all, tot_in, cnts, szs = symbolize_pc_file(tc, bin_p, target, pf)
            prof_res[label] = {"wall_s": dt, "total": max(tot_all, 1), "in_bin": tot_in, "counts": cnts, "sizes": szs}
        elif target == "windows":
            pf = os.path.join(work, f"prof_{label}.txt")
            prof_exe = os.path.join(bundle_dir, "prof_win.exe")
            t0 = time.perf_counter()
            r = subprocess.run(
                [prof_exe, pf, bin_p, "release", "--jobs=1", f"--out-dir={od}"],
                cwd=REPO, env=env_base, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            dt = time.perf_counter() - t0
            if r.returncode != 0 or not os.path.exists(pf):
                print(f"[profile] win {label} failed (rc={r.returncode}): {r.stderr.decode('utf-8','replace')[-400:]}", flush=True)
                continue
            tot_all, tot_in, cnts, szs = symbolize_pc_file(tc, bin_p, target, pf)
            prof_res[label] = {"wall_s": dt, "total": max(tot_all, 1), "in_bin": tot_in, "counts": cnts, "sizes": szs}
        elif target == "macos":
            samply = shutil.which("samply")
            if samply:
                pf = os.path.join(work, f"prof_{label}.json.gz")
                t0 = time.perf_counter()
                r = subprocess.run(
                    [samply, "record", "--save-only", "--rate", "1000", "-o", pf, "--", bin_p, "release", "--jobs=1", f"--out-dir={od}"],
                    cwd=REPO, env=env_base, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                )
                dt = time.perf_counter() - t0
                if r.returncode == 0 and os.path.exists(pf):
                    nm_addrs, nm_names, szs = load_nm_symbols(tc, bin_p, target)
                    tot, cnts = parse_firefox_profile(pf, nm_addrs=nm_addrs, nm_names=nm_names, bin_name=os.path.basename(bin_p), strip_us=True)
                    prof_res[label] = {"wall_s": dt, "total": max(tot, 1), "counts": cnts, "sizes": szs}
                    continue
                print(f"[profile] samply failed on macOS ({r.returncode}), falling back to /usr/bin/sample: {r.stderr.decode('utf-8','replace')[-300:]}", flush=True)
            # Fallback: macOS /usr/bin/sample
            p = subprocess.Popen([bin_p, "release", "--jobs=1", f"--out-dir={od}"], cwd=REPO, env=env_base, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            t0 = time.perf_counter()
            sf = os.path.join(work, f"sample_{label}.txt")
            subprocess.run(["sample", str(p.pid), "30", "1", "-file", sf], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            p.wait()
            dt = time.perf_counter() - t0
            cnts = {}
            tot = 0
            if os.path.exists(sf):
                in_tot = False
                for l in open(sf, errors="replace"):
                    if "Total number in stack" in l:
                        in_tot = True
                        continue
                    if in_tot:
                        m = re.match(r"\s*(\d+)\s+(\S+)", l)
                        if m:
                            c, nm = int(m.group(1)), m.group(2)
                            cnts[nm] = cnts.get(nm, 0) + c
                            tot += c
            _, _, szs = load_nm_symbols(tc, bin_p, target)
            prof_res[label] = {"wall_s": dt, "total": max(tot, 1), "counts": cnts, "sizes": szs}

    if "clang" in prof_res and "lir" in prof_res:
        pc, pl = prof_res["clang"], prof_res["lir"]
        all_fns = set(pc["counts"].keys()) | set(pl["counts"].keys())
        rows = []
        for fn in all_fns:
            sc = pc["counts"].get(fn, 0)
            sl = pl["counts"].get(fn, 0)
            tc_s = pc["wall_s"] * sc / pc["total"]
            tl_s = pl["wall_s"] * sl / pl["total"]
            rows.append((tl_s - tc_s, tl_s, tc_s, 100.0 * sl / pl["total"], 100.0 * sc / pc["total"], pc["sizes"].get(fn, 0), pl["sizes"].get(fn, 0), fn))
        rows.sort(reverse=True)
        print(f"PROFILE_SUMMARY target={target} clang_wall={pc['wall_s']:.2f}s lir_wall={pl['wall_s']:.2f}s clang_samples={pc['total']} lir_samples={pl['total']}", flush=True)
        print(f"{'delta_ms':>9s} {'lir_ms':>8s} {'clg_ms':>8s} {'lir%':>6s} {'clg%':>6s} {'clgB':>7s} {'lirB':>7s}  function", flush=True)
        for d, tl, tc_v, plp, pcp, csz, lsz, fn in rows[:30]:
            print(f"{d*1000:+9.1f} {tl*1000:8.1f} {tc_v*1000:8.1f} {plp:5.2f}% {pcp:5.2f}% {csz:7d} {lsz:7d}  {fn}", flush=True)
        # Also print top 15 by absolute LIR time
        rows_abs = sorted(rows, key=lambda r: r[1], reverse=True)
        print(f"--- TOP 15 BY LIR TIME ({target}) ---", flush=True)
        for d, tl, tc_v, plp, pcp, csz, lsz, fn in rows_abs[:15]:
            print(f"{d*1000:+9.1f} {tl*1000:8.1f} {tc_v*1000:8.1f} {plp:5.2f}% {pcp:5.2f}% {csz:7d} {lsz:7d}  {fn}", flush=True)


def bench(target, bundle_dir, slot):
    tc = toolchain_for(target)
    model, ncpu = cpu_info()
    binext = tc["binext"]
    out_ext = ".wasm" if target == "wasm" else binext
    print(f"[bench] target={target} slot={slot} cpu={model} ncpu={ncpu} clang={tc['clang_ver']}", flush=True)

    # Ensure executables have +x after artifact download
    for fn in os.listdir(bundle_dir):
        p = os.path.join(bundle_dir, fn)
        if os.path.isfile(p) and not fn.endswith((".json", ".gz", ".txt", ".wasm")):
            try:
                os.chmod(p, 0o755)
            except Exception:
                pass

    work = tempfile.mkdtemp(prefix=f"exp_bench_{target}_s{slot}_")
    # Place executables two levels under REPO so std/ and ffi/ resolve identically on all OSes (incl. Windows).
    bin_stage = os.path.join(REPO, "build", f"exp_s{slot}")
    shutil.rmtree(bin_stage, ignore_errors=True)
    os.makedirs(bin_stage, exist_ok=True)
    def stage_bin(name):
        src = os.path.join(bundle_dir, name)
        dst = os.path.join(bin_stage, name)
        shutil.copy2(src, dst)
        if not name.endswith(".wasm"):
            try:
                os.chmod(dst, 0o755)
            except Exception:
                pass
        return dst

    out_clang = stage_bin(f"out-clang{out_ext}")
    out_lir = stage_bin(f"out-lir{out_ext}")
    native_ref = stage_bin(f"native-ref{out_ext}")
    out_clang_sym = stage_bin(f"out-clang-sym{out_ext}")
    out_lir_sym = stage_bin(f"out-lir-sym{out_ext}")
    lir_cc = os.path.join(bundle_dir, f"lir-cc{binext}")
    superc = stage_bin(f"super-c{binext}")
    ldflags_file = os.path.join(bundle_dir, "ldflags.txt")
    ldflags = read_shell_tokens(ldflags_file)
    wasi_sysroot = os.path.join(tc["wasi"], "share", "wasi-sysroot") if target == "wasm" else ""

    # 1. Stage 1 timing on slot 1 (parallel clang -O3 -flto=full vs lir-cc)
    if int(slot) == 1:
        ll_dir = os.path.join(work, "ll")
        os.makedirs(ll_dir, exist_ok=True)
        with tarfile.open(os.path.join(bundle_dir, "ll.tar.gz"), "r:gz") as tar:
            tar.extractall(ll_dir)
        ll_files = sorted([os.path.join(ll_dir, f) for f in os.listdir(ll_dir) if f.endswith(".ll")])
        compiler_lir = os.path.join(work, "compiler.lir")
        with gzip.open(os.path.join(bundle_dir, "compiler.lir.gz"), "rb") as fin, open(compiler_lir, "wb") as fout:
            shutil.copyfileobj(fin, fout)
        if os.path.exists(os.path.join(bundle_dir, "compiler.lir.asm")):
            shutil.copy2(os.path.join(bundle_dir, "compiler.lir.asm"), compiler_lir + ".asm")

        s1_c = run_clang_lto(tc, ll_files, ldflags, os.path.join(work, f"s1_c{out_ext}"), ncpu, strip=True)
        s1_l = run_lir_cc(lir_cc, compiler_lir, os.path.join(work, f"s1_l{out_ext}"), target, ldflags_file, ncpu, strip=True, sysroot=wasi_sysroot)
        print(f"EXP_S1 target={target} slot={slot} cpu=\"{model}\" ncpu={ncpu} clang_wall={s1_c['wall_s']:.3f} lir_wall={s1_l['wall_s']:.3f} clang_cpu={s1_c['cpu_s']:.3f} lir_cpu={s1_l['cpu_s']:.3f} speedup_wall={s1_c['wall_s']/s1_l['wall_s']:.2f}x", flush=True)
        shutil.rmtree(ll_dir, ignore_errors=True)
        if os.path.exists(compiler_lir):
            os.remove(compiler_lir)

    # 2. Stage 2 benchmark (interleaved: clang, lir, ref)
    env = os.environ.copy()
    env.pop("SC_STD_DIR", None)
    env["SC_NO_CACHE"] = "1"
    env["SC_NO_EMIT_CACHE"] = "1"
    env["SC_NO_TU_CACHE"] = "1"

    bins = [("clang", out_clang), ("lir", out_lir), ("ref", native_ref)]

    if target == "wasm":
        # Compile .wasm -> .cwasm with wasmtime compile and time AOT compile too
        cw_bins = []
        aot_s = {}
        for label, wp in bins:
            cw = os.path.join(work, f"{label}.cwasm")
            t0 = time.perf_counter()
            subprocess.run([tc["wasmtime"], "compile", wp, "-o", cw], check=True)
            aot_s[label] = time.perf_counter() - t0
            cw_bins.append((label, wp, cw))

        def run_s2_one(label, wp, cw, jobs):
            od = os.path.join(work, f"s2_{label}_j{jobs}")
            shutil.rmtree(od, ignore_errors=True)
            wasi_sdk = tc["wasi"]
            trans = f"{tc['wasmtime']} run --allow-precompiled --dir=/ --env WASI_SDK_PATH={wasi_sdk} --argv0 {os.path.join(REPO, 'super-c.wasm')} -- {cw}"
            cmd = [superc, "build", "--target=wasm", "--profile=release", "--no-lint", f"--jobs={jobs}", f"--transpiler={trans}", f"--out-dir={od}", "-o", os.path.join(od, "out.wasm")]
            res = measure_proc(cmd, cwd=REPO, env=env)
            if res["exit"] != 0:
                raise RuntimeError(f"wasm Stage2 {label} j{jobs} failed: {res['stderr']}")
            return res, os.path.join(od, "out.wasm")

        par_res = {k: [] for k, _, _ in cw_bins}
        for rd in range(2):
            for label, wp, cw in cw_bins:
                r, _ = run_s2_one(label, wp, cw, ncpu)
                par_res[label].append(r)
        # Wasm32 is single-threaded, so par == 1T.
        ser_res = par_res
    else:
        def run_s2_one(label, bp, jobs):
            od = os.path.join(work, f"s2_{label}_j{jobs}")
            shutil.rmtree(od, ignore_errors=True)
            cmd = [bp, "release", "--no-lint", f"--jobs={jobs}", f"--out-dir={od}"]
            res = measure_proc(cmd, cwd=REPO, env=env)
            if res["exit"] != 0:
                raise RuntimeError(f"Stage2 {label} j{jobs} failed: {res['stderr']}")
            return res, os.path.join(od, "release", f"super-c{binext}")

        # Single fast warmup to populate OS page cache
        run_s2_one("ref", native_ref, ncpu)

        par_res = {k: [] for k, _ in bins}
        ser_res = {k: [] for k, _ in bins}
        produced = {}
        for rd in range(2):
            for label, bp in bins:
                r, ob = run_s2_one(label, bp, ncpu)
                par_res[label].append(r)
                produced[label] = ob
        if int(slot) <= 2:
            for label, bp in bins:
                r, _ = run_s2_one(label, bp, 1)
                ser_res[label].append(r)
        else:
            ser_res = par_res

        ref_b = open(produced["ref"], "rb").read()
        ident_c = open(produced["clang"], "rb").read() == ref_b
        ident_l = open(produced["lir"], "rb").read() == ref_b
        print(f"EXP_IDENT target={target} slot={slot} clang_eq_ref={ident_c} lir_eq_ref={ident_l}", flush=True)

    def med(rows, key):
        return statistics.median([r[key] for r in rows])

    pc_w, pl_w, pr_w = med(par_res["clang"], "wall_s"), med(par_res["lir"], "wall_s"), med(par_res["ref"], "wall_s")
    pc_c, pl_c, pr_c = med(par_res["clang"], "cpu_s"), med(par_res["lir"], "cpu_s"), med(par_res["ref"], "cpu_s")
    sc_w, sl_w, sr_w = med(ser_res["clang"], "wall_s"), med(ser_res["lir"], "wall_s"), med(ser_res["ref"], "wall_s")
    sc_c, sl_c, sr_c = med(ser_res["clang"], "cpu_s"), med(ser_res["lir"], "cpu_s"), med(ser_res["ref"], "cpu_s")

    print(
        f"EXP_S2 target={target} slot={slot} cpu=\"{model}\" ncpu={ncpu} "
        f"par_clang_w={pc_w:.3f} par_lir_w={pl_w:.3f} par_ref_w={pr_w:.3f} "
        f"par_lir_vs_clang={(pl_w/pc_w - 1)*100:+.2f}% par_ref_vs_clang={(pr_w/pc_w - 1)*100:+.2f}% "
        f"par_clang_cpu={pc_c:.3f} par_lir_cpu={pl_c:.3f} par_ref_cpu={pr_c:.3f} "
        f"s1t_clang_w={sc_w:.3f} s1t_lir_w={sl_w:.3f} s1t_ref_w={sr_w:.3f} "
        f"s1t_lir_vs_clang={(sl_w/sc_w - 1)*100:+.2f}% s1t_ref_vs_clang={(sr_w/sc_w - 1)*100:+.2f}% "
        f"sz_clang={os.path.getsize(out_clang)} sz_lir={os.path.getsize(out_lir)} sz_ref={os.path.getsize(native_ref)}",
        flush=True,
    )

    if int(slot) == 1:
        profile_pair(tc, target, bundle_dir, out_clang_sym, out_lir_sym, work)

    shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "prepare":
        prepare(sys.argv[2], sys.argv[3])
    elif mode == "bench":
        bench(sys.argv[2], sys.argv[3], sys.argv[4])
    else:
        raise SystemExit("usage: run_probe.py prepare|bench <target> <dir> [slot]")
