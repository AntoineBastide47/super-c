// Client-side WebAssembly compiler playground assets and bundle staging for `super-c doc`.
// Emits the browser playground workspace (`play.html` main body, `play.js`, `play-worker.js`)
// with a complete in-memory WASI Preview 1 runtime, and optionally stages `super-c.wasm` plus a
// deterministic `std-bundle.json` snapshot of `std/` and `ffi/` under `<out_dir>/play/`.
import ast::ast as ast;
import module::loader as loader;
import std::platform::fs as pfs;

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

/// Stage `wasm_path` and a deterministic `std-bundle.json` snapshot of `std/` and `ffi/` under
/// `<out_dir>/play/` for the in-browser WebAssembly compiler playground.
///
/// Errors: Returns 1 if reading `wasm_path`, walking `std_dir`, or writing output fails; 0 on success.
pub(package) fn stage_wasm_bundle(out_dir: str, wasm_path: str, std_dir: str) i32 {
    let play_dir = join_path(out_dir, "play");
    if pfs::mkdir_all(&play_dir).is_err() {
        eprintln("doc: failed to create playground directory '{}'", &play_dir);
        return 1;
    }
    let (ok, wasm_bytes) = read_file_bytes(wasm_path);
    if !ok || wasm_bytes.len() == 0 {
        eprintln("doc: failed to read wasm compiler '{}'", wasm_path);
        return 1;
    }
    let dst_wasm = join_path(&play_dir, "super-c.wasm");
    let wslice = unsafe Slice::<u8> { ptr: wasm_bytes.as_ptr(), len: wasm_bytes.len() };
    if pfs::publish(&dst_wasm, wslice).is_err() {
        eprintln("doc: failed to write '{}'", &dst_wasm);
        return 1;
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
        return 1;
    }

    let mut man = String::from_str(
        "{\"bundled\":true,\"wasm\":\"play/super-c.wasm\",\"std\":\"play/std-bundle.json\",\"stdFiles\":",
    );
    man.push_u64(written as u64);
    man.push_str("}\n");
    let dst_man = join_path(&play_dir, "manifest.json");
    if pfs::publish(&dst_man, ast::str_bytes(&man)).is_err() {
        eprintln("doc: failed to write '{}'", &dst_man);
        return 1;
    }
    return 0;
}

/// Render the main `<main>` workspace markup for `play.html`.
pub(package) fn play_main_html(has_wasm: bool) String {
    let mut out = String::with_capacity(4096);
    out.push_str("<main class=\"play-shell\" id=\"top\" data-bundled=\"");
    if has_wasm {
        out.push_str("true");
    } else {
        out.push_str("false");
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
    <button id="btn-check" class="btn" type="button" title="Typecheck, borrowcheck, and verify proofs">Check</button>
    <button id="btn-emit-c" class="btn" type="button" title="Emit portable C11 output">Emit C11</button>
    <button id="btn-fmt" class="btn" type="button" title="Format source with super-c fmt">Format</button>
    <button id="btn-share" class="btn" type="button" title="Copy shareable URL">Share</button>
    <button id="btn-reset" class="btn" type="button" title="Reset current example">Reset</button>
  </div>
</div>
<div id="play-banner" class="play-banner" hidden></div>
<div class="play-workspace">
  <section class="play-pane play-editor-pane">
    <div class="play-pane-head">
      <span class="play-pane-label">main.spc</span>
      <span id="play-status" class="play-status">Initializing Wasm compiler...</span>
    </div>
    <div class="play-editor-wrap">
      <pre id="play-gutter" class="play-gutter" aria-hidden="true">1</pre>
      <textarea id="play-code" class="play-code" spellcheck="false" autocomplete="off" autocorrect="off" autocapitalize="off" aria-label="Super-C source code"></textarea>
    </div>
  </section>
  <section class="play-pane play-output-pane">
    <div class="play-pane-head">
      <div class="play-tabs" role="tablist">
        <button class="play-tab active" type="button" data-tab="output" role="tab" aria-selected="true">Output</button>
        <button class="play-tab" type="button" data-tab="emitc" role="tab" aria-selected="false">Emitted C11</button>
      </div>
      <span id="play-metrics" class="play-metrics"></span>
    </div>
    <pre id="play-output" class="play-output">Ready. Press Run (Cmd/Ctrl+Enter) to compile and execute in your browser via WebAssembly.</pre>
    <pre id="play-emitc" class="play-output" hidden>Click "Emit C11" to inspect the C11 code generated by super-c.</pre>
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

  var shell = document.querySelector('.play-shell');
  var codeEl = document.getElementById('play-code');
  var gutterEl = document.getElementById('play-gutter');
  var outputEl = document.getElementById('play-output');
  var emitcEl = document.getElementById('play-emitc');
  var statusEl = document.getElementById('play-status');
  var metricsEl = document.getElementById('play-metrics');
  var bannerEl = document.getElementById('play-banner');
  var loaderEl = document.getElementById('play-local-loader');
  var exampleEl = document.getElementById('play-example');
  var btnRun = document.getElementById('btn-run');
  var btnCheck = document.getElementById('btn-check');
  var btnEmitC = document.getElementById('btn-emit-c');
  var btnFmt = document.getElementById('btn-fmt');
  var btnShare = document.getElementById('btn-share');
  var btnReset = document.getElementById('btn-reset');
  var pickWasm = document.getElementById('pick-wasm');
  var pickStd = document.getElementById('pick-std');
  var tabs = document.querySelectorAll('.play-tab');
  if (!shell || !codeEl) return;

  var worker = null;
  var ready = false;
  var busy = false;
  var reqId = 0;
  var localWasmBuf = null;
  var localStdJson = null;

  function setStatus(text, cls) {
    statusEl.textContent = text;
    statusEl.className = 'play-status' + (cls ? ' ' + cls : '');
  }

  function showBanner(msg) {
    if (!msg) { bannerEl.hidden = true; bannerEl.textContent = ''; return; }
    bannerEl.textContent = msg;
    bannerEl.hidden = false;
  }

  function setBusy(v) {
    busy = v;
    btnRun.disabled = v || !ready;
    btnCheck.disabled = v || !ready;
    btnEmitC.disabled = v || !ready;
    btnFmt.disabled = v || !ready;
  }

  function updateGutter() {
    var lines = codeEl.value.split('\n').length;
    var nums = [];
    for (var i = 1; i <= lines; i++) nums.push(String(i));
    gutterEl.textContent = nums.join('\n');
  }

  function switchTab(name) {
    for (var i = 0; i < tabs.length; i++) {
      var active = tabs[i].getAttribute('data-tab') === name;
      tabs[i].classList.toggle('active', active);
      tabs[i].setAttribute('aria-selected', active ? 'true' : 'false');
    }
    outputEl.hidden = name !== 'output';
    emitcEl.hidden = name !== 'emitc';
  }

  for (var t = 0; t < tabs.length; t++) {
    tabs[t].addEventListener('click', function () {
      switchTab(this.getAttribute('data-tab'));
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

  function loadInitialCode() {
    var h = window.location.hash || '';
    if (h.indexOf('#code=') === 0) {
      var decoded = decodeShare(h.slice(6));
      if (decoded !== null) {
        codeEl.value = decoded;
        updateGutter();
        return;
      }
    }
    try {
      var saved = sessionStorage.getItem('sc_play_snippet');
      if (saved) {
        sessionStorage.removeItem('sc_play_snippet');
        codeEl.value = saved;
        updateGutter();
        return;
      }
    } catch (_) {}
    codeEl.value = EXAMPLES.hello;
    updateGutter();
  }

  function startWorker() {
    if (window.location.protocol === 'file:') {
      setStatus('HTTP required for WebAssembly Worker', 'status-warn');
      showBanner('Browsers restrict Web Workers and Wasm fetch on file:// URLs. Serve this folder locally: python3 -m http.server -d . 8000');
      loaderEl.hidden = false;
      setBusy(false);
      return;
    }
    try {
      worker = new Worker('play-worker.js');
    } catch (err) {
      setStatus('Worker unavailable', 'status-err');
      showBanner('Could not start playground worker: ' + String(err));
      loaderEl.hidden = false;
      return;
    }
    worker.onmessage = function (ev) {
      var msg = ev.data || {};
      if (msg.type === 'ready') {
        ready = true;
        loaderEl.hidden = true;
        showBanner('');
        setStatus('Ready (Wasm, ' + msg.stdFiles + ' std files)', 'status-ok');
        setBusy(false);
      } else if (msg.type === 'not-bundled') {
        ready = false;
        loaderEl.hidden = false;
        setStatus('Wasm bundle not staged', 'status-warn');
        setBusy(false);
      } else if (msg.type === 'status') {
        setStatus(msg.text || 'Working...', 'status-busy');
      } else if (msg.type === 'result') {
        setBusy(false);
        var mode = msg.mode;
        if (mode === 'fmt') {
          if (msg.exitCode === 0 && typeof msg.formatted === 'string') {
            codeEl.value = msg.formatted;
            updateGutter();
            setStatus('Formatted in ' + msg.compileMs + ' ms', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Format failed.').trim();
            setStatus('Format failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'emit-c') {
          if (msg.exitCode === 0 && msg.emittedC) {
            emitcEl.textContent = msg.emittedC;
            switchTab('emitc');
            metricsEl.textContent = 'C11 emitted in ' + msg.compileMs + ' ms';
            setStatus('Emitted C11', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Emit C11 failed.').trim();
            setStatus('Emit C11 failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        switchTab('output');
        var parts = [];
        if (msg.stdout) parts.push(msg.stdout);
        if (msg.stderr) parts.push(msg.stderr);
        if (parts.length === 0) {
          parts.push(msg.exitCode === 0 ? '(no output)' : 'Exited with status ' + msg.exitCode);
        }
        outputEl.textContent = parts.join(parts.length > 1 && !parts[0].endsWith('\n') ? '\n' : '');
        if (mode === 'run') {
          var timing = 'compile ' + msg.compileMs + ' ms';
          if (typeof msg.runMs === 'number') timing += ' · run ' + msg.runMs + ' ms';
          metricsEl.textContent = timing + ' · exit ' + msg.exitCode;
        } else {
          metricsEl.textContent = 'check ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
        }
        setStatus(msg.exitCode === 0 ? 'Success' : 'Failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
      } else if (msg.type === 'error') {
        setBusy(false);
        switchTab('output');
        outputEl.textContent = 'Error: ' + (msg.error || 'Unknown error');
        setStatus('Error', 'status-err');
      }
    };
    worker.postMessage({ type: 'init', bundled: shell.getAttribute('data-bundled') === 'true' });
  }

  function runAction(mode) {
    if (!ready || busy || !worker) return;
    setBusy(true);
    reqId += 1;
    metricsEl.textContent = '';
    setStatus(mode === 'run' ? 'Compiling & running...' : mode === 'check' ? 'Checking...' : mode === 'emit-c' ? 'Emitting C11...' : 'Formatting...', 'status-busy');
    worker.postMessage({ type: 'exec', id: reqId, mode: mode, code: codeEl.value });
  }

  codeEl.addEventListener('input', updateGutter);
  codeEl.addEventListener('scroll', function () { gutterEl.scrollTop = codeEl.scrollTop; });
  codeEl.addEventListener('keydown', function (ev) {
    if ((ev.metaKey || ev.ctrlKey) && ev.key === 'Enter') {
      ev.preventDefault();
      runAction('run');
      return;
    }
    if (ev.key === 'Tab') {
      ev.preventDefault();
      var start = codeEl.selectionStart;
      var end = codeEl.selectionEnd;
      codeEl.value = codeEl.value.slice(0, start) + '    ' + codeEl.value.slice(end);
      codeEl.selectionStart = codeEl.selectionEnd = start + 4;
      updateGutter();
    }
  });

  exampleEl.addEventListener('change', function () {
    var k = exampleEl.value;
    if (EXAMPLES[k]) {
      codeEl.value = EXAMPLES[k];
      updateGutter();
    }
  });

  btnRun.addEventListener('click', function () { runAction('run'); });
  btnCheck.addEventListener('click', function () { runAction('check'); });
  btnEmitC.addEventListener('click', function () { runAction('emit-c'); });
  btnFmt.addEventListener('click', function () { runAction('fmt'); });
  btnReset.addEventListener('click', function () {
    var k = exampleEl.value;
    codeEl.value = EXAMPLES[k] || EXAMPLES.hello;
    updateGutter();
  });
  btnShare.addEventListener('click', function () {
    var url = window.location.href.split('#')[0] + '#code=' + encodeShare(codeEl.value);
    window.history.replaceState(null, '', url);
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(url).then(function () {
        setStatus('Share link copied to clipboard', 'status-ok');
      }).catch(function () {
        setStatus('Updated URL hash', 'status-ok');
      });
    } else {
      setStatus('Updated URL hash', 'status-ok');
    }
  });

  function tryLoadLocalBundle() {
    if (!localWasmBuf || !localStdJson || !worker) return;
    setStatus('Loading local bundle...', 'status-busy');
    worker.postMessage({ type: 'load-local', wasmBytes: localWasmBuf, stdBundle: localStdJson }, [localWasmBuf]);
    localWasmBuf = null;
  }

  if (pickWasm) {
    pickWasm.addEventListener('change', function () {
      var f = pickWasm.files && pickWasm.files[0];
      if (!f) return;
      f.arrayBuffer().then(function (buf) {
        localWasmBuf = buf;
        setStatus(localStdJson ? 'Loading local bundle...' : 'Loaded super-c.wasm — now select std-bundle.json', 'status-busy');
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
        setStatus(localWasmBuf ? 'Loading local bundle...' : 'Loaded std-bundle.json — now select super-c.wasm', 'status-busy');
        tryLoadLocalBundle();
      });
    });
  }

  loadInitialCode();
  setBusy(false);
  startWorker();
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

  function runWasmSync(module, fs, args, envList) {
    var memory = null;
    var stdoutChunks = [];
    var stderrChunks = [];
    var fds = new Map();
    fds.set(0, { kind: 'stdio', fd: 0 });
    fds.set(1, { kind: 'stdio', fd: 1 });
    fds.set(2, { kind: 'stdio', fd: 2 });
    fds.set(3, { kind: 'preopen', path: '/', pos: 0, flags: 0 });
    var nextFd = 4;

    function dv() { return new DataView(memory.buffer); }
    function u8() { return new Uint8Array(memory.buffer); }

    function readStr(ptr, len) {
      return DECODER.decode(u8().subarray(ptr, ptr + len));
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
        v.setUint32(nreadPtr, 0, true);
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
      clock_time_get: function (_clockId, _precision, timePtr) {
        dv().setBigUint64(timePtr, BigInt(Date.now()) * 1000000n, true);
        return ESUCCESS;
      },
      random_get: function (bufPtr, bufLen) {
        var dst = u8().subarray(bufPtr, bufPtr + bufLen);
        if (typeof crypto !== 'undefined' && crypto.getRandomValues) {
          for (var off = 0; off < bufLen; off += 65536) {
            crypto.getRandomValues(dst.subarray(off, Math.min(off + 65536, bufLen)));
          }
        } else {
          for (var i = 0; i < bufLen; i++) dst[i] = (Math.random() * 256) | 0;
        }
        return ESUCCESS;
      },
      sched_yield: function () { return ESUCCESS; },
      proc_exit: function (code) { throw new WasiExit(code); },
      poll_oneoff: function (_inPtr, _outPtr, nsubs, neventsPtr) {
        dv().setUint32(neventsPtr, nsubs, true);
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

    var inst = new WebAssembly.Instance(module, { wasi_snapshot_preview1: wasi });
    memory = inst.exports.memory;
    var exitCode = 0;
    try {
      inst.exports._start();
    } catch (err) {
      if (err instanceof WasiExit) {
        exitCode = err.code;
      } else {
        stderrChunks.push(ENCODER.encode('\nRuntime trap: ' + String(err) + '\n'));
        exitCode = 1;
      }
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

    return {
      exitCode: exitCode,
      stdout: joinChunks(stdoutChunks),
      stderr: joinChunks(stderrChunks)
    };
  }

  function createSession(compilerModule, stdBundle) {
    var fs = new MemFS();
    fs.mkdirp('/work');
    fs.mkdirp('/tmp');
    fs.mkdirp('/tmp/cache');
    var hkeys = Object.keys(WASI_SYSROOT_HEADERS);
    for (var hi = 0; hi < hkeys.length; hi++) {
      fs.writeText('/' + hkeys[hi], WASI_SYSROOT_HEADERS[hkeys[hi]]);
    }
    var stdKeys = Object.keys(stdBundle || {});
    for (var si = 0; si < stdKeys.length; si++) {
      fs.writeText('/sc/' + stdKeys[si], stdBundle[stdKeys[si]]);
    }
    var baseEnv = [
      'SC_STD_DIR=/sc/std',
      'WASI_SYSROOT=/sysroot',
      'SC_CACHE_DIR=/tmp/cache',
      'TMPDIR=/tmp',
      'HOME=/work'
    ];

    function exec(mode, code) {
      fs.removeTree('/work/build');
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
      if (mode === 'check') {
        var rc = runWasmSync(compilerModule, fs, ['super-c', 'lint', '--target=wasm', '--jobs=1', '/work/main.spc'], baseEnv);
        return {
          mode: 'check',
          exitCode: rc.exitCode,
          stdout: rc.stdout,
          stderr: rc.stderr,
          compileMs: Date.now() - t0
        };
      }
      if (mode === 'emit-c') {
        var re = runWasmSync(compilerModule, fs, ['super-c', 'build', '--target=wasm', '--emit-c', '--jobs=1', '--out-dir=/work/emitc', '/work/main.spc'], baseEnv);
        var compileMs = Date.now() - t0;
        var emitted = '';
        if (re.exitCode === 0) {
          var files = [];
          fs.nodes.forEach(function (node, k) {
            if (node.kind === 'file' && k.indexOf('/work/emitc/') === 0 && (k.endsWith('.c') || k.endsWith('.h'))) {
              files.push(k);
            }
          });
          files.sort();
          var chunks = [];
          for (var i = 0; i < files.length; i++) {
            chunks.push('/* === ' + files[i].slice('/work/emitc/'.length) + ' === */\n' + fs.readText(files[i]));
          }
          emitted = chunks.join('\n\n');
        }
        return {
          mode: 'emit-c',
          exitCode: re.exitCode,
          stdout: re.stdout,
          stderr: re.stderr,
          emittedC: emitted,
          compileMs: compileMs
        };
      }
      // Default: compile to wasm and execute.
      var rb = runWasmSync(compilerModule, fs, ['super-c', 'build', '--target=wasm', '--jobs=1', '--out-dir=/work/build', '/work/main.spc', '-o', '/work/out.wasm'], baseEnv);
      var cMs = Date.now() - t0;
      if (rb.exitCode !== 0) {
        return {
          mode: 'run',
          exitCode: rb.exitCode,
          stdout: rb.stdout,
          stderr: rb.stderr,
          compileMs: cMs
        };
      }
      var outBytes = fs.readBytes('/work/out.wasm');
      if (!outBytes) {
        return {
          mode: 'run',
          exitCode: 1,
          stdout: rb.stdout,
          stderr: rb.stderr + '\nplayground: compiler did not emit /work/out.wasm',
          compileMs: cMs
        };
      }
      var t1 = Date.now();
      var userMod = new WebAssembly.Module(outBytes);
      var userFs = new MemFS();
      userFs.mkdirp('/work');
      userFs.mkdirp('/tmp');
      var rr = runWasmSync(userMod, userFs, ['main'], ['HOME=/work', 'TMPDIR=/tmp']);
      return {
        mode: 'run',
        exitCode: rr.exitCode,
        stdout: rr.stdout,
        stderr: (rb.stderr ? rb.stderr + '\n' : '') + rr.stderr,
        compileMs: cMs,
        runMs: Date.now() - t1
      };
    }

    return { fs: fs, exec: exec, stdFiles: stdKeys.length };
  }

  // Browser Web Worker entrypoint.
  if (typeof self !== 'undefined' && typeof self.postMessage === 'function' && typeof module === 'undefined') {
    var session = null;

    self.onmessage = function (ev) {
      var msg = ev.data || {};
      if (msg.type === 'init') {
        if (!msg.bundled) {
          fetch('play/manifest.json').then(function (r) {
            if (!r.ok) throw new Error('missing');
            return r.json();
          }).then(function (man) {
            if (!man || !man.bundled) throw new Error('not-bundled');
            return loadFromUrls(man.wasm || 'play/super-c.wasm', man.std || 'play/std-bundle.json');
          }).catch(function () {
            self.postMessage({ type: 'not-bundled' });
          });
          return;
        }
        loadFromUrls('play/super-c.wasm', 'play/std-bundle.json').catch(function () {
          self.postMessage({ type: 'not-bundled' });
        });
        return;
      }
      if (msg.type === 'load-local') {
        try {
          var mod = new WebAssembly.Module(msg.wasmBytes);
          session = createSession(mod, msg.stdBundle || {});
          self.postMessage({ type: 'ready', stdFiles: session.stdFiles });
        } catch (err) {
          self.postMessage({ type: 'error', error: String(err) });
        }
        return;
      }
      if (msg.type === 'exec') {
        if (!session) {
          self.postMessage({ type: 'error', error: 'Compiler is not loaded.' });
          return;
        }
        try {
          var res = session.exec(msg.mode || 'run', msg.code || '');
          res.type = 'result';
          res.id = msg.id;
          self.postMessage(res);
        } catch (err) {
          self.postMessage({ type: 'error', error: String(err) });
        }
      }
    };

    function loadFromUrls(wasmUrl, stdUrl) {
      self.postMessage({ type: 'status', text: 'Downloading super-c.wasm & std...' });
      return Promise.all([
        fetch(wasmUrl).then(function (r) {
          if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + wasmUrl);
          return r.arrayBuffer();
        }),
        fetch(stdUrl).then(function (r) {
          if (!r.ok) throw new Error('HTTP ' + r.status + ' for ' + stdUrl);
          return r.json();
        })
      ]).then(function (pair) {
        self.postMessage({ type: 'status', text: 'Compiling WebAssembly module...' });
        return WebAssembly.compile(pair[0]).then(function (mod) {
          session = createSession(mod, pair[1]);
          self.postMessage({ type: 'ready', stdFiles: session.stdFiles });
        });
      });
    }
  }

  // Node.js CommonJS export for automated end-to-end verification.
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = {
      MemFS: MemFS,
      runWasmSync: runWasmSync,
      createSession: createSession,
      WASI_SYSROOT_HEADERS: WASI_SYSROOT_HEADERS
    };
  }
})();
)";
}
