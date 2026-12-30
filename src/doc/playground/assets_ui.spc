// Embedded browser playground UI script.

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

  var cachedExampleSnapshots = null;
  var activeUnmount = null;

  function mountPlay() {
  var shell = document.querySelector('.play-shell');
  var editorWrap = document.getElementById('play-editor-wrap');
  var editorStage = document.getElementById('play-editor-stage');
  var surfaceEl = document.getElementById('play-surface');
  var selLayerEl = document.getElementById('play-sel-layer');
  var caretEl = document.getElementById('play-caret');
  var codeEl = document.getElementById('play-code');
  var highlightEl = document.getElementById('play-highlight');
  var gutterEl = document.getElementById('play-gutter');
  var outputEl = document.getElementById('play-output');
  var problemsEl = document.getElementById('play-problems');
  var probCountEl = document.getElementById('play-prob-count');
  var hotspotEl = document.getElementById('play-hotspot');
  var inspectPanelEl = document.getElementById('play-inspect');
  var inspectBodyEl = document.getElementById('play-inspect-body');
  var stageBtns = document.querySelectorAll('.play-stage-btn');
  var statusEl = document.getElementById('play-status');
  var lspBadgeEl = document.getElementById('play-lsp-badge');
  var btnHints = document.getElementById('btn-hints');
  var hoverEl = document.getElementById('play-hover');
  var sigEl = document.getElementById('play-sig');
  var compEl = document.getElementById('play-complete');
  var metricsEl = document.getElementById('play-metrics');
  var bannerEl = document.getElementById('play-banner');
  var loaderEl = document.getElementById('play-local-loader');
  var exampleEl = document.getElementById('play-example');
  var targetEl = document.getElementById('play-target');
  var profileEl = document.getElementById('play-profile');
  var flagsEl = document.getElementById('play-flags');
  var btnRun = document.getElementById('btn-run');
  var btnTest = document.getElementById('btn-test');
  var btnBench = document.getElementById('btn-bench');
  var btnInspect = document.getElementById('btn-inspect');
  var btnCheck = document.getElementById('btn-check');
  var btnLint = document.getElementById('btn-lint');
  var btnHotspot = document.getElementById('btn-hotspot');
  var btnDownloadC = document.getElementById('btn-download-c');
  var btnFmt = document.getElementById('btn-fmt');
  var btnShare = document.getElementById('btn-share');
  var btnReset = document.getElementById('btn-reset');
  var pickWasm = document.getElementById('pick-wasm');
  var pickStd = document.getElementById('pick-std');
  var tabs = document.querySelectorAll('.play-tab');
  if (!shell || !codeEl) return null;

  var mounted = true;
  var globalCleanups = [];
  function addGlobal(target, type, fn, opts) {
    target.addEventListener(type, fn, opts);
    globalCleanups.push([target, type, fn, opts]);
  }

  var SC_CODE = window.__SC_CODE__;
  var COMP_KINDS = {
    1: { tag: 'T', cls: '' },
    2: { tag: 'm', cls: 'comp-kind-fn' },
    3: { tag: 'f', cls: 'comp-kind-fn' },
    4: { tag: 'c', cls: 'comp-kind-fn' },
    5: { tag: 'p', cls: 'comp-kind-var' },
    6: { tag: 'v', cls: 'comp-kind-var' },
    7: { tag: 'S', cls: 'comp-kind-type' },
    8: { tag: 'I', cls: 'comp-kind-type' },
    9: { tag: 'M', cls: 'comp-kind-mod' },
    10: { tag: 'p', cls: 'comp-kind-var' },
    12: { tag: 'V', cls: 'comp-kind-var' },
    13: { tag: 'E', cls: 'comp-kind-type' },
    14: { tag: 'k', cls: 'comp-kind-kw' },
    15: { tag: '@', cls: 'comp-kind-attr' },
    20: { tag: 'e', cls: 'comp-kind-type' },
    21: { tag: 'C', cls: 'comp-kind-var' },
    22: { tag: 'S', cls: 'comp-kind-type' },
    25: { tag: 'T', cls: 'comp-kind-type' }
  };

  var worker = null;
  var workerPort = null;
  var workerHandle = null;
  var exampleSnapshots = cachedExampleSnapshots;
  var ready = false;
  var busy = false;
  var reqId = 0;
  var activeTab = 'output';
  var activeInspectStage = 'asm';
  var lastOutputMode = 'run';
  var inspectData = null;
  var inspectKey = '';
  var hotspotKey = '';
  var pendingTabAction = '';
  var inspectColorMap = {};
  var gbHoverLine = 0;
  var lspVersion = 0;
  var lspSyncTimer = null;
  var hoverTimer = null;
  var hoverHideTimer = null;
  var hoverPointerInside = false;
  var lastHoverReqId = 0;
  var lastHoverCoord = null;
  var compTimer = null;
  var lastCompReqId = 0;
  var lastSigReqId = 0;
  var lastDefReqId = 0;
  var lastFmtReqId = 0;
  var showHints = true;
  var lspReady = false;
  var warmedOnce = false;
  var currentDiags = [];
  var currentSemTokens = [];
  var currentHints = [];
  var lastSyncedCode = '';
  var compRawItems = [];
  var compItems = [];
  var compSel = 0;
  var compStartOff = 0;
  var compLine = -1;
  var compTriggerCtx = '';
  var compListEl = null;
  var compDocEl = null;
  var compRowEls = [];
  var lastCompMouseX = -1;
  var lastCompMouseY = -1;
  var suppressNextContextMenu = false;
  var undoStack = [];
  var redoStack = [];
  var lastUndoTs = 0;
  var undoApplying = false;
  var charMetrics = null;
  var lineHintLayout = {};
  var activeGutterLine = -1;
  var caretTypingTimer = null;
  var dragState = null;
  var ctrlKeyDown = false;
  var ctrlHoverLink = null;
  var localWasmBuf = null;
  var localStdJson = null;

  function escHtml(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  function setStatus(text, cls) {
    statusEl.textContent = text;
    statusEl.className = 'play-status' + (cls ? ' ' + cls : '');
  }

  function setLspBadge(text, cls) {
    if (!lspBadgeEl) return;
    lspBadgeEl.textContent = text;
    lspBadgeEl.className = 'play-lsp-badge' + (cls ? ' ' + cls : '');
  }

  function showBanner(msg) {
    if (!msg) { bannerEl.hidden = true; bannerEl.textContent = ''; return; }
    bannerEl.textContent = msg;
    bannerEl.hidden = false;
  }

  function setBusy(v) {
    busy = v;
    btnRun.disabled = v || !ready;
    if (btnTest) btnTest.disabled = v || !ready;
    if (btnBench) btnBench.disabled = v || !ready;
    if (btnInspect) btnInspect.disabled = v || !ready;
    btnCheck.disabled = v || !ready;
    if (btnLint) btnLint.disabled = v || !ready;
    if (btnHotspot) btnHotspot.disabled = v || !ready;
    if (btnDownloadC) btnDownloadC.disabled = v || !ready;
    btnFmt.disabled = v || !ready;
    if (!v && ready && pendingTabAction) {
      var act = pendingTabAction;
      pendingTabAction = '';
      if (act === 'inspect' && activeTab === 'inspect' && (!inspectData || inspectKey !== currentInspectKey())) {
        runAction('inspect');
      } else if (act === 'hotspot' && activeTab === 'hotspot' && hotspotKey !== codeEl.value) {
        runAction('hotspot');
      }
    }
  }

  function parseCompilerFlags(raw) {
    var s = String(raw || '').trim();
    if (!s) return [];
    var out = [];
    var cur = '';
    var q = '';
    for (var i = 0; i < s.length; i++) {
      var ch = s.charAt(i);
      if (q) {
        if (ch === q) q = '';
        else cur += ch;
      } else if (ch === '"' || ch === '\'') {
        q = ch;
      } else if (/\s/.test(ch)) {
        if (cur) { out.push(cur); cur = ''; }
      } else {
        cur += ch;
      }
    }
    if (cur) out.push(cur);
    return out;
  }

  function detectHostTarget() {
    var ua = (navigator && navigator.userAgent) ? String(navigator.userAgent) : '';
    var plat = (navigator && navigator.userAgentData && navigator.userAgentData.platform)
      ? String(navigator.userAgentData.platform)
      : ((navigator && navigator.platform) ? String(navigator.platform) : '');
    var lowPlat = plat.toLowerCase();
    var lowUa = ua.toLowerCase();
    var os = 'linux';
    if (lowPlat.indexOf('mac') >= 0 || /macintosh|mac os x|iphone|ipad|ipod/.test(lowUa)) {
      os = 'macos';
    } else if (lowPlat.indexOf('win') >= 0 || /windows/.test(lowUa)) {
      os = 'windows';
    } else if (lowPlat.indexOf('linux') >= 0 || lowPlat.indexOf('android') >= 0 || /linux|android|cros/.test(lowUa)) {
      os = 'linux';
    }
    var arch = 'x86_64';
    if (os === 'macos') {
      arch = 'aarch64';
    } else if (os === 'windows') {
      arch = 'x86_64';
    } else if (/aarch64|arm64|armv8|armv9/.test(lowUa) || /aarch64|arm64|arm/.test(lowPlat)) {
      arch = 'aarch64';
    }
    return { target: os, arch: arch };
  }

  var userPickedTarget = false;
  function applyDetectedTarget() {
    if (!targetEl) return;
    var det = detectHostTarget();
    var setIfValid = function (os, arch) {
      if (userPickedTarget || !targetEl) return;
      var val = os + ':' + arch;
      for (var i = 0; i < targetEl.options.length; i++) {
        if (targetEl.options[i].value === val) {
          if (targetEl.value !== val) {
            targetEl.value = val;
            if (activeTab === 'inspect' && ready && !busy) {
              runAction('inspect');
            }
          }
          return;
        }
      }
    };
    setIfValid(det.target, det.arch);
    try {
      if (navigator && navigator.userAgentData && typeof navigator.userAgentData.getHighEntropyValues === 'function') {
        navigator.userAgentData.getHighEntropyValues(['architecture']).then(function (hv) {
          var a = String((hv && hv.architecture) || '').toLowerCase();
          if (a === 'arm') setIfValid(det.target, 'aarch64');
          else if (a === 'x86') setIfValid(det.target, 'x86_64');
        }).catch(function () {});
      }
    } catch (_) {}
  }

  function getCompilerOpts() {
    var tv = targetEl ? String(targetEl.value || 'linux:x86_64') : 'linux:x86_64';
    var parts = tv.split(':');
    var target = parts[0] || 'linux';
    var arch = parts[1] || 'x86_64';
    var profile = profileEl ? String(profileEl.value || 'release') : 'release';
    var flags = profile === 'custom'
      ? parseCompilerFlags(flagsEl ? flagsEl.value : '-O2')
      : ['--profile=' + profile];
    return { target: target, arch: arch, profile: profile, flags: flags };
  }

  function syncProfileControls() {
    if (!flagsEl || !profileEl) return;
    flagsEl.hidden = profileEl.value !== 'custom';
  }

  function isInspectTab(name) {
    return name === 'inspect';
  }

  function currentInspectKey() {
    var o = getCompilerOpts();
    return codeEl.value + '\0' + o.target + ':' + o.arch + '\0' + o.flags.join(' ');
  }

  function highlightInspectLine(line, kind) {
    return SC_CODE.highlightInspectLine(line, kind);
  }

  function buildInspectColorMap(stage) {
    var map = {};
    var nextBand = 0;
    var seen = [];
    if (stage && Array.isArray(stage.lines)) {
      for (var i = 0; i < stage.lines.length; i++) {
        var ln = stage.lines[i] | 0;
        if (ln > 0 && map[ln] === undefined) {
          map[ln] = -1;
          seen.push(ln);
        }
      }
    }
    seen.sort(function (a, b) { return a - b; });
    for (var j = 0; j < seen.length; j++) {
      map[seen[j]] = nextBand % 8;
      nextBand += 1;
    }
    return map;
  }

  function renderInspectStage(el, stage, kind) {
    if (!el) return;
    var text = stage && typeof stage.text === 'string' ? stage.text : '';
    var linesMap = stage && Array.isArray(stage.lines) ? stage.lines : [];
    if (!text) {
      el.innerHTML = '<div class="play-inspect-empty">No user functions in output (add --std in Flags to include std).</div>';
      return;
    }
    var rows = text.split('\n');
    if (rows.length > 0 && rows[rows.length - 1] === '') rows.pop();
    var html = [];
    for (var i = 0; i < rows.length; i++) {
      var srcLn = i < linesMap.length ? (linesMap[i] | 0) : 0;
      var cls = 'ins-line';
      var attr = '';
      if (srcLn > 0) {
        var band = inspectColorMap[srcLn];
        if (band !== undefined) cls += ' gb-c' + band;
        attr = ' data-src-line="' + srcLn + '" title="Line ' + srcLn + '"';
      }
      html.push('<div class="' + cls + '"' + attr + '><span class="ins-ln">' + (i + 1) + '</span><span class="ins-code">' + highlightInspectLine(rows[i], kind) + '</span></div>');
    }
    el.innerHTML = html.join('');
  }

  function syncInspectHighlights(srcLine) {
    var active = srcLine | 0;
    if (!inspectBodyEl || (inspectPanelEl && inspectPanelEl.hidden)) return;
    var rows = inspectBodyEl.querySelectorAll('.ins-line[data-src-line]');
    for (var i = 0; i < rows.length; i++) {
      var ln = parseInt(rows[i].getAttribute('data-src-line'), 10) || 0;
      rows[i].classList.toggle('gb-active', active > 0 && ln === active);
    }
  }

  function setGbHoverLine(srcLine) {
    var next = srcLine | 0;
    if (next === gbHoverLine) return;
    gbHoverLine = next;
    syncInspectHighlights(gbHoverLine);
    renderCaretAndSelection(false);
  }

  function renderActiveInspectStage() {
    if (!inspectBodyEl || !inspectData) return;
    var stage = activeInspectStage === 'lir'
      ? inspectData.lir
      : activeInspectStage === 'optlir'
        ? inspectData.optLir
        : inspectData.asm;
    var kind = activeInspectStage === 'asm' ? 'asm' : 'lir';
    inspectColorMap = buildInspectColorMap(stage);
    renderInspectStage(inspectBodyEl, stage, kind);
    gbHoverLine = 0;
    renderCaretAndSelection(false);
  }

  function setInspectStage(stage) {
    activeInspectStage = stage;
    for (var i = 0; i < stageBtns.length; i++) {
      var on = stageBtns[i].getAttribute('data-stage') === stage;
      stageBtns[i].classList.toggle('active', on);
      stageBtns[i].setAttribute('aria-selected', on ? 'true' : 'false');
    }
    if (inspectData) renderActiveInspectStage();
  }

  function renderInspectResult(data) {
    inspectData = data;
    renderActiveInspectStage();
  }

  function buildTarArchive(files, rootDir) {
    var enc = new TextEncoder();
    var mtime = Math.floor(Date.now() / 1000).toString(8);
    while (mtime.length < 11) mtime = '0' + mtime;
    var chunks = [];
    var totalLen = 0;

    function writeAscii(buf, off, maxLen, str) {
      var bytes = enc.encode(str);
      var n = Math.min(bytes.length, maxLen);
      for (var i = 0; i < n; i++) buf[off + i] = bytes[i];
    }

    for (var i = 0; i < files.length; i++) {
      var rel = String(files[i].path || '').replace(/^\/+/, '');
      if (!rel) continue;
      var fullPath = rootDir ? (rootDir + '/' + rel) : rel;
      var data = enc.encode(String(files[i].text || ''));
      var hdr = new Uint8Array(512);
      var namePart = fullPath;
      var prefixPart = '';
      if (enc.encode(fullPath).length > 100) {
        var slash = fullPath.lastIndexOf('/');
        if (slash > 0) {
          prefixPart = fullPath.slice(0, slash);
          namePart = fullPath.slice(slash + 1);
        }
      }
      writeAscii(hdr, 0, 100, namePart);
      writeAscii(hdr, 100, 8, '0000644\0');
      writeAscii(hdr, 108, 8, '0000000\0');
      writeAscii(hdr, 116, 8, '0000000\0');
      var szOct = data.length.toString(8);
      while (szOct.length < 11) szOct = '0' + szOct;
      writeAscii(hdr, 124, 12, szOct + '\0');
      writeAscii(hdr, 136, 12, mtime + '\0');
      for (var c = 148; c < 156; c++) hdr[c] = 32;
      hdr[156] = 48;
      writeAscii(hdr, 257, 6, 'ustar\0');
      writeAscii(hdr, 263, 2, '00');
      if (prefixPart) writeAscii(hdr, 345, 155, prefixPart);
      var sum = 0;
      for (var b = 0; b < 512; b++) sum += hdr[b];
      var chk = sum.toString(8);
      while (chk.length < 6) chk = '0' + chk;
      writeAscii(hdr, 148, 8, chk + '\0 ');
      chunks.push(hdr);
      totalLen += 512;
      if (data.length > 0) {
        chunks.push(data);
        totalLen += data.length;
        var pad = (512 - (data.length % 512)) % 512;
        if (pad > 0) {
          chunks.push(new Uint8Array(pad));
          totalLen += pad;
        }
      }
    }
    chunks.push(new Uint8Array(1024));
    totalLen += 1024;
    var out = new Uint8Array(totalLen);
    var pos = 0;
    for (var j = 0; j < chunks.length; j++) {
      out.set(chunks[j], pos);
      pos += chunks[j].length;
    }
    return out;
  }

  function getCharMetrics() {
    if (charMetrics) return charMetrics;
    var cs = window.getComputedStyle(highlightEl || codeEl);
    var probe = document.createElement('span');
    probe.style.fontFamily = cs.fontFamily;
    probe.style.fontSize = cs.fontSize;
    probe.style.lineHeight = cs.lineHeight;
    probe.style.letterSpacing = cs.letterSpacing;
    probe.style.fontVariantLigatures = 'none';
    probe.style.position = 'fixed';
    probe.style.visibility = 'hidden';
    probe.style.whiteSpace = 'pre';
    probe.textContent = 'MMMMMMMMMM';
    document.body.appendChild(probe);
    var rect = probe.getBoundingClientRect();
    document.body.removeChild(probe);
    var lh = parseFloat(cs.lineHeight);
    if (!lh || isNaN(lh)) lh = rect.height || 22;
    charMetrics = {
      cw: rect.width / 10 || 8.1,
      lh: lh,
      padTop: parseFloat(cs.paddingTop) || 14,
      padLeft: parseFloat(cs.paddingLeft) || 16
    };
    return charMetrics;
  }

  function visualCol(line, col) {
    var vc = 0;
    var lim = Math.min(Math.max(0, col), line.length);
    for (var i = 0; i < lim; i++) {
      if (line.charCodeAt(i) === 9) vc += 4 - (vc % 4);
      else vc += 1;
    }
    return vc;
  }

  function charColFromVisual(line, targetVc, round) {
    if (targetVc <= 0) return 0;
    var vc = 0;
    for (var i = 0; i < line.length; i++) {
      var step = line.charCodeAt(i) === 9 ? (4 - (vc % 4)) : 1;
      if (targetVc < vc + step) {
        if (round && (targetVc - vc) >= step * 0.5) return i + 1;
        return i;
      }
      vc += step;
    }
    return line.length;
  }

  function offsetToPos(text, off) {
    var line = 0;
    var col = 0;
    var lim = Math.min(Math.max(0, off), text.length);
    for (var i = 0; i < lim; i++) {
      if (text.charCodeAt(i) === 10) {
        line += 1;
        col = 0;
      } else {
        col += 1;
      }
    }
    return { line: line, character: col };
  }

  function posToOffset(text, line, character) {
    var curLine = 0;
    var i = 0;
    while (i < text.length && curLine < line) {
      if (text.charCodeAt(i) === 10) curLine += 1;
      i += 1;
    }
    var lineEnd = text.indexOf('\n', i);
    if (lineEnd < 0) lineEnd = text.length;
    return Math.min(i + Math.max(0, character), lineEnd);
  }

  function posToSurfaceCoords(line, character, linesOpt) {
    var m = getCharMetrics();
    var lines = linesOpt || codeEl.value.split('\n');
    var lineText = lines[line] || '';
    var col = Math.max(0, Math.min(character, lineText.length));
    var extraX = 0;
    var hl = lineHintLayout[line];
    if (hl && hl.length) {
      for (var i = 0; i < hl.length; i++) {
        if (hl[i].col < col) extraX += hl[i].width;
        else break;
      }
    }
    var vc = visualCol(lineText, col);
    return {
      x: m.padLeft + vc * m.cw + extraX,
      y: m.padTop + line * m.lh,
      lh: m.lh
    };
  }

  function posToClientCoords(line, character) {
    var host = editorStage || highlightEl || codeEl;
    var rect = host.getBoundingClientRect();
    var sc = posToSurfaceCoords(line, character);
    return {
      x: rect.left + sc.x - host.scrollLeft,
      y: rect.top + sc.y - host.scrollTop,
      lh: sc.lh
    };
  }

  function clientToPos(clientX, clientY, clampForClick) {
    var host = editorStage || highlightEl || codeEl;
    var rect = host.getBoundingClientRect();
    var m = getCharMetrics();
    var relX = clientX - rect.left + host.scrollLeft - m.padLeft;
    var relY = clientY - rect.top + host.scrollTop - m.padTop;
    var lines = codeEl.value.split('\n');
    var line = Math.floor(relY / m.lh);
    if (clampForClick) {
      if (line < 0) line = 0;
      if (line >= lines.length) line = lines.length - 1;
    } else {
      if (relY < 0 || relX < 0 || line < 0 || line >= lines.length) return null;
    }
    var lineText = lines[line] || '';
    if (relX <= 0) return { line: line, character: 0 };
    var extra = 0;
    var hl = lineHintLayout[line];
    if (hl && hl.length) {
      for (var i = 0; i < hl.length; i++) {
        var h = hl[i];
        var hx = visualCol(lineText, h.col) * m.cw + extra;
        if (relX < hx) break;
        if (relX < hx + h.width) {
          if (!clampForClick) return null;
          return { line: line, character: Math.min(h.col, lineText.length) };
        }
        extra += h.width;
      }
    }
    var targetVc = (relX - extra) / m.cw;
    if (!clampForClick) {
      var maxVc = visualCol(lineText, lineText.length);
      if (targetVc > maxVc + 0.25) return null;
    }
    var col = charColFromVisual(lineText, targetVc, !!clampForClick);
    return { line: line, character: col };
  }

  function wordBoundsAt(lineText, col) {
    var len = lineText.length;
    if (len === 0) return { start: 0, end: 0 };
    var idx = Math.min(Math.max(0, col), len - 1);
    if (idx > 0 && !/[A-Za-z0-9_]/.test(lineText.charAt(idx)) && /[A-Za-z0-9_]/.test(lineText.charAt(idx - 1))) {
      idx -= 1;
    }
    var ch = lineText.charAt(idx);
    var re = /[A-Za-z0-9_]/.test(ch) ? /[A-Za-z0-9_]/ : (/\s/.test(ch) ? /\s/ : /[^\sA-Za-z0-9_]/);
    var s = idx;
    var e = idx + 1;
    while (s > 0 && re.test(lineText.charAt(s - 1))) s -= 1;
    while (e < len && re.test(lineText.charAt(e))) e += 1;
    return { start: s, end: e };
  }

  function measureInlayHints() {
    lineHintLayout = {};
    if (!highlightEl) return;
    var slots = highlightEl.querySelectorAll('.inlay-slot');
    if (!slots || !slots.length) return;
    var m = getCharMetrics();
    for (var i = 0; i < slots.length; i++) {
      var slot = slots[i];
      var ln = parseInt(slot.getAttribute('data-line'), 10);
      var col = parseInt(slot.getAttribute('data-col'), 10);
      if (isNaN(ln) || isNaN(col)) continue;
      var w = 0;
      if (slot.getBoundingClientRect) w = slot.getBoundingClientRect().width;
      if (!w) w = slot.offsetWidth || ((slot.textContent || '').length * m.cw * 0.88 + 14);
      if (!lineHintLayout[ln]) lineHintLayout[ln] = [];
      lineHintLayout[ln].push({ col: col, width: w });
    }
    for (var k in lineHintLayout) {
      if (Object.prototype.hasOwnProperty.call(lineHintLayout, k)) {
        lineHintLayout[k].sort(function (a, b) { return a.col - b.col; });
      }
    }
  }

  function hintLabelText(hint) {
    if (!hint) return '';
    if (typeof hint.label === 'string') return hint.label;
    if (Array.isArray(hint.label)) {
      var parts = [];
      for (var i = 0; i < hint.label.length; i++) {
        var p = hint.label[i];
        if (typeof p === 'string') parts.push(p);
        else if (p && typeof p.value === 'string') parts.push(p.value);
      }
      return parts.join('');
    }
    return '';
  }

  function markCaretTyping() {
    if (!caretEl) return;
    caretEl.classList.add('typing');
    if (caretTypingTimer) clearTimeout(caretTypingTimer);
    caretTypingTimer = setTimeout(function () {
      caretTypingTimer = null;
      if (caretEl) caretEl.classList.remove('typing');
    }, 520);
  }

  function updateActiveGutter(line) {
    if (!gutterEl) return;
    if (activeGutterLine >= 0 && gutterEl.children[activeGutterLine]) {
      gutterEl.children[activeGutterLine].classList.remove('gut-active');
    }
    activeGutterLine = line;
    if (line >= 0 && gutterEl.children[line]) {
      gutterEl.children[line].classList.add('gut-active');
    }
  }

  function renderCaretAndSelection(keepSolid) {
    var text = codeEl.value;
    var lines = text.split('\n');
    var sOff = codeEl.selectionStart || 0;
    var eOff = codeEl.selectionEnd || 0;
    var caretOff = (codeEl.selectionDirection === 'backward') ? sOff : eOff;
    var caretPos = offsetToPos(text, caretOff);
    var caretPt = posToSurfaceCoords(caretPos.line, caretPos.character, lines);
    var isFocused = document.activeElement === codeEl;
    if (editorStage) editorStage.classList.toggle('focused', isFocused);
    updateActiveGutter(caretPos.line);

    if (selLayerEl) {
      var html = [];
      if (isInspectTab(activeTab) && inspectData) {
        var activeSrcLine = gbHoverLine > 0 ? gbHoverLine : (caretPos.line + 1);
        var mGb = getCharMetrics();
        for (var lnGb = 0; lnGb < lines.length; lnGb++) {
          var bandGb = inspectColorMap[lnGb + 1];
          if (bandGb !== undefined) {
            var topGb = mGb.padTop + lnGb * mGb.lh;
            var clsGb = 'ed-gb-band gb-c' + bandGb + ((lnGb + 1) === activeSrcLine ? ' gb-active' : '');
            html.push('<div class="' + clsGb + '" style="top:' + topGb + 'px"></div>');
          }
        }
        if (gbHoverLine === 0) syncInspectHighlights(caretPos.line + 1);
      }
      html.push('<div class="ed-active-line" style="top:' + caretPt.y + 'px"></div>');
      if (eOff > sOff) {
        var sp = offsetToPos(text, sOff);
        var ep = offsetToPos(text, eOff);
        var m = getCharMetrics();
        for (var ln = sp.line; ln <= ep.line; ln++) {
          var c0 = ln === sp.line ? sp.character : 0;
          var c1 = ln === ep.line ? ep.character : (lines[ln] || '').length;
          var p0 = posToSurfaceCoords(ln, c0, lines);
          var p1 = posToSurfaceCoords(ln, c1, lines);
          var w = Math.max(0, p1.x - p0.x);
          if (ln < ep.line) w += m.cw * 0.65;
          if (w < 2 && ln < ep.line) w = m.cw * 0.65;
          if (w > 0) {
            html.push('<div class="ed-sel" style="left:' + p0.x + 'px;top:' + p0.y + 'px;width:' + w + 'px"></div>');
          }
        }
      }
      if (ctrlKeyDown && ctrlHoverLink) {
        var lp0 = posToSurfaceCoords(ctrlHoverLink.line, ctrlHoverLink.start, lines);
        var lp1 = posToSurfaceCoords(ctrlHoverLink.line, ctrlHoverLink.end, lines);
        var lw = Math.max(4, lp1.x - lp0.x);
        html.push('<div class="ed-def-link" style="left:' + lp0.x + 'px;top:' + lp0.y + 'px;width:' + lw + 'px"></div>');
      }
      selLayerEl.innerHTML = html.join('');
    }

    if (caretEl) {
      caretEl.style.left = Math.round(caretPt.x) + 'px';
      caretEl.style.top = Math.round(caretPt.y) + 'px';
      caretEl.hidden = !isFocused;
      if (keepSolid && isFocused) markCaretTyping();
    }

    codeEl.style.left = Math.round(caretPt.x) + 'px';
    codeEl.style.top = Math.round(caretPt.y) + 'px';
  }

  function ensureCaretVisible() {
    if (!editorStage) return;
    var text = codeEl.value;
    var caretOff = (codeEl.selectionDirection === 'backward') ? (codeEl.selectionStart || 0) : (codeEl.selectionEnd || 0);
    var caretPos = offsetToPos(text, caretOff);
    var pt = posToSurfaceCoords(caretPos.line, caretPos.character);
    var m = getCharMetrics();
    var padV = m.lh * 1.5;
    var padH = m.cw * 4;
    if (pt.y < editorStage.scrollTop + m.padTop) {
      editorStage.scrollTop = Math.max(0, pt.y - m.padTop);
    } else if (pt.y + m.lh > editorStage.scrollTop + editorStage.clientHeight - 8) {
      editorStage.scrollTop = Math.max(0, pt.y + m.lh - editorStage.clientHeight + padV);
    }
    if (pt.x < editorStage.scrollLeft + m.padLeft) {
      editorStage.scrollLeft = Math.max(0, pt.x - m.padLeft - padH);
    } else if (pt.x > editorStage.scrollLeft + editorStage.clientWidth - padH) {
      editorStage.scrollLeft = Math.max(0, pt.x - editorStage.clientWidth + padH);
    }
    syncScroll();
  }

  function renderEditorOverlay() {
    var text = codeEl.value;
    var lines = text.split('\n');
    var diagByLine = {};
    var lineSev = {};
    for (var di = 0; di < currentDiags.length; di++) {
      var d = currentDiags[di];
      if (!d || !d.range || !d.range.start) continue;
      var sl = d.range.start.line;
      var sc = d.range.start.character;
      var el = d.range.end ? d.range.end.line : sl;
      var ec = d.range.end ? d.range.end.character : sc + 1;
      var sev = d.severity || 1;
      if (!lineSev[sl] || sev < lineSev[sl]) lineSev[sl] = sev;
      for (var ln = sl; ln <= Math.min(el, lines.length - 1); ln++) {
        if (!diagByLine[ln]) diagByLine[ln] = [];
        var segS = ln === sl ? sc : 0;
        var segE = ln === el ? ec : lines[ln].length;
        if (segE <= segS) segE = Math.min(lines[ln].length, segS + 1);
        diagByLine[ln].push({ start: segS, end: segE, sev: sev });
      }
    }

    var semByLine = SC_CODE.decodeSemTokens(currentSemTokens);
    var hintsByLine = {};
    if (showHints && currentHints && currentHints.length) {
      for (var hi = 0; hi < currentHints.length; hi++) {
        var h = currentHints[hi];
        if (!h || !h.position) continue;
        var hl = h.position.line;
        var hc = typeof h.position.character === 'number' ? h.position.character : 0;
        var lbl = hintLabelText(h);
        if (!lbl) continue;
        if (!hintsByLine[hl]) hintsByLine[hl] = [];
        hintsByLine[hl].push({ col: hc, label: lbl });
      }
    }

    var rendered = SC_CODE.renderCodeLines(text, {
      semByLine: semByLine,
      diagByLine: diagByLine,
      lineSev: lineSev,
      hintsByLine: hintsByLine
    });
    if (gutterEl) {
      gutterEl.innerHTML = rendered.gutterHtml;
      activeGutterLine = -1;
    }
    if (!highlightEl) return;
    highlightEl.innerHTML = rendered.highlightHtml;
    measureInlayHints();
    renderCaretAndSelection(false);
  }

  function renderProblems() {
    var errs = 0;
    var warns = 0;
    for (var i = 0; i < currentDiags.length; i++) {
      var sev = currentDiags[i].severity || 1;
      if (sev === 1) errs += 1;
      else if (sev === 2) warns += 1;
    }
    if (probCountEl) {
      probCountEl.textContent = String(currentDiags.length);
      probCountEl.className = 'play-prob-count' + (errs > 0 ? ' has-err' : warns > 0 ? ' has-warn' : '');
    }
    if (lspReady) {
      if (errs > 0) {
        setLspBadge('LSP · ' + errs + (errs === 1 ? ' error' : ' errors'), 'lsp-err');
      } else if (warns > 0) {
        setLspBadge('LSP · ' + warns + (warns === 1 ? ' warning' : ' warnings'), 'lsp-warn');
      } else {
        setLspBadge('LSP · ok', 'lsp-ok');
      }
    }
    if (!problemsEl) return;
    problemsEl.textContent = '';
    if (currentDiags.length === 0) {
      var emp = document.createElement('div');
      emp.className = 'play-prob-empty';
      emp.textContent = lspReady ? 'No problems have been detected in the workspace.' : 'No diagnostics.';
      problemsEl.appendChild(emp);
      return;
    }
    var hdr = document.createElement('div');
    hdr.className = 'play-prob-file';
    hdr.innerHTML = '<span>main.spc</span><span class="play-prob-file-badge">' + currentDiags.length + '</span>';
    problemsEl.appendChild(hdr);
    for (var j = 0; j < currentDiags.length; j++) {
      (function (diag) {
        var row = document.createElement('button');
        row.type = 'button';
        row.className = 'play-prob-row';
        var sev = diag.severity || 1;
        var iconTxt = sev === 1 ? '&times;' : sev === 2 ? '&#9650;' : 'i';
        var iconCls = sev === 1 ? 'prob-icon-err' : sev === 2 ? 'prob-icon-warn' : 'prob-icon-info';
        var sl = diag.range && diag.range.start ? diag.range.start.line + 1 : 1;
        var sc = diag.range && diag.range.start ? diag.range.start.character + 1 : 1;
        var srcTag = 'super-c' + (diag.code ? '\x28' + diag.code + '\x29' : '');
        row.innerHTML = '<span class="prob-icon ' + iconCls + '" aria-hidden="true">' + iconTxt + '</span>' +
          '<span class="prob-msg">' + escHtml(diag.message || '') + '</span>' +
          '<span class="prob-src">' + escHtml(srcTag) + '</span>' +
          '<span class="prob-loc">[Ln ' + sl + ', Col ' + sc + ']</span>';
        row.addEventListener('click', function () {
          jumpToRange(diag.range);
        });
        problemsEl.appendChild(row);
        if (diag.relatedInformation && diag.relatedInformation.length) {
          for (var ri = 0; ri < diag.relatedInformation.length; ri++) {
            (function (info) {
              if (!info || !info.location || !info.location.range || !info.location.range.start) return;
              var rrow = document.createElement('button');
              rrow.type = 'button';
              rrow.className = 'play-prob-row';
              rrow.style.paddingLeft = '26px';
              var rl = info.location.range.start.line + 1;
              var rc = info.location.range.start.character + 1;
              rrow.innerHTML = '<span class="prob-icon prob-icon-info" aria-hidden="true">i</span>' +
                '<span class="prob-msg">' + escHtml(info.message || '') + '</span>' +
                '<span class="prob-loc">[Ln ' + rl + ', Col ' + rc + ']</span>';
              rrow.addEventListener('click', function () {
                jumpToRange(info.location.range);
              });
              problemsEl.appendChild(rrow);
            })(diag.relatedInformation[ri]);
          }
        }
      })(currentDiags[j]);
    }
  }

  function jumpToRange(range) {
    if (!range || !range.start) return;
    var text = codeEl.value;
    var s = posToOffset(text, range.start.line, range.start.character);
    var e = range.end ? posToOffset(text, range.end.line, range.end.character) : s;
    codeEl.focus({ preventScroll: true });
    codeEl.setSelectionRange(s, Math.max(s, e));
    renderCaretAndSelection(true);
    if (editorStage) {
      var m = getCharMetrics();
      var targetY = Math.max(0, range.start.line * m.lh - editorStage.clientHeight / 3);
      editorStage.scrollTop = targetY;
      syncScroll();
    }
  }

  function syncScroll() {
    if (gutterEl && editorStage) gutterEl.scrollTop = editorStage.scrollTop;
  }

  function hideHover() {
    if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
    if (hoverEl) hoverEl.hidden = true;
    lastHoverCoord = null;
  }

  function scheduleHideHover() {
    if (hoverHideTimer) clearTimeout(hoverHideTimer);
    hoverHideTimer = setTimeout(function () {
      hoverHideTimer = null;
      if (!hoverPointerInside) hideHover();
    }, 220);
  }

  function hideSig() {
    if (sigEl) sigEl.hidden = true;
  }

  function hideComplete() {
    if (compTimer) { clearTimeout(compTimer); compTimer = null; }
    if (compEl) compEl.hidden = true;
    compRawItems = [];
    compItems = [];
    compRowEls = [];
    compListEl = null;
    compDocEl = null;
    compSel = 0;
    compLine = -1;
    compTriggerCtx = '';
  }

  function resetHistory() {
    undoStack = [{
      value: codeEl.value,
      start: codeEl.selectionStart || 0,
      end: codeEl.selectionEnd || 0
    }];
    redoStack = [];
    lastUndoTs = Date.now();
  }

  function recordHistory(forceNew) {
    if (undoApplying) return;
    var snap = {
      value: codeEl.value,
      start: codeEl.selectionStart || 0,
      end: codeEl.selectionEnd || 0
    };
    var now = Date.now();
    if (undoStack.length === 0) {
      undoStack.push(snap);
      redoStack = [];
      lastUndoTs = now;
      return;
    }
    var top = undoStack[undoStack.length - 1];
    if (top.value === snap.value) {
      top.start = snap.start;
      top.end = snap.end;
      return;
    }
    var delta = Math.abs(snap.value.length - top.value.length);
    var coalescable = !forceNew && delta === 1 && (now - lastUndoTs) < 450 && undoStack.length > 1;
    if (coalescable) {
      undoStack[undoStack.length - 1] = snap;
    } else {
      undoStack.push(snap);
      if (undoStack.length > 200) undoStack.shift();
    }
    redoStack = [];
    lastUndoTs = now;
  }

  function applyHistorySnap(snap) {
    if (!snap) return;
    undoApplying = true;
    codeEl.value = snap.value;
    codeEl.selectionStart = snap.start;
    codeEl.selectionEnd = snap.end;
    undoApplying = false;
    hideHover();
    hideComplete();
    hideSig();
    onEditorChanged(false);
    codeEl.focus({ preventScroll: true });
    renderCaretAndSelection(true);
    ensureCaretVisible();
  }

  function performUndo() {
    if (undoStack.length <= 1) return;
    var cur = undoStack.pop();
    redoStack.push(cur);
    if (redoStack.length > 200) redoStack.shift();
    applyHistorySnap(undoStack[undoStack.length - 1]);
  }

  function performRedo() {
    if (redoStack.length === 0) return;
    var next = redoStack.pop();
    undoStack.push(next);
    if (undoStack.length > 200) undoStack.shift();
    applyHistorySnap(next);
  }

  function positionPopover(el, x, y, lh, preferAbove) {
    if (!el) return;
    var vw = window.innerWidth || 900;
    var vh = window.innerHeight || 600;
    el.style.left = '0px';
    el.style.top = '0px';
    el.hidden = false;
    var popW = el.offsetWidth || 280;
    var popH = el.offsetHeight || 80;
    var left = Math.max(8, Math.min(x, vw - popW - 10));
    var top;
    if (preferAbove) {
      top = y - popH - 6;
      if (top < 8) top = y + lh + 6;
      if (top + popH > vh - 8) top = Math.max(8, vh - popH - 8);
    } else {
      top = y + lh + 4;
      if (top + popH > vh - 8 && y - popH - 6 >= 8) top = y - popH - 6;
      if (top + popH > vh - 8) top = Math.max(8, vh - popH - 8);
    }
    el.style.left = Math.round(left) + 'px';
    el.style.top = Math.round(top) + 'px';
  }

  function highlightSuperC(code) {
    return SC_CODE.highlightSuperC(code);
  }

  function renderInlineMd(text) {
    var s = escHtml(text);
    // Intra-doc links like [`String::cstr`] -> clean accented code ref without raw brackets.
    s = s.replace(/\x5b`([^`]+)`\x5d/g, '<code class="hover-ref">$1</code>');
    // Standard markdown links [label](url).
    s = s.replace(/\x5b([^\x5d]+)\x5d\x28(https?:\/\/[^\x29]+)\x29/g, '<a href="$2" target="_blank" rel="noopener">$1</a>');
    // Inline code spans.
    s = s.replace(/`([^`]+)`/g, '<code>$1</code>');
    // Bold and italic.
    s = s.replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>');
    s = s.replace(/(^|[^*])\*([^*\n]+)\*/g, '$1<em>$2</em>');
    return s;
  }

  function renderMdProse(text) {
    var lines = String(text || '').split('\n');
    var html = [];
    var para = [];
    var inList = false;
    function flushPara() {
      if (para.length) {
        html.push('<p>' + renderInlineMd(para.join(' ')) + '</p>');
        para = [];
      }
    }
    function closeList() {
      if (inList) {
        html.push('</ul>');
        inList = false;
      }
    }
    for (var i = 0; i < lines.length; i++) {
      var ln = lines[i].trim();
      if (!ln) {
        flushPara();
        closeList();
        continue;
      }
      var hm = /^(#{1,3})\s+(.+)$/.exec(ln);
      if (hm) {
        flushPara();
        closeList();
        var tag = 'h' + hm[1].length;
        html.push('<' + tag + '>' + renderInlineMd(hm[2]) + '</' + tag + '>');
        continue;
      }
      var lm = /^(?:[-*]|\d+\.)\s+(.+)$/.exec(ln);
      if (lm) {
        flushPara();
        if (!inList) { html.push('<ul>'); inList = true; }
        html.push('<li>' + renderInlineMd(lm[1]) + '</li>');
        continue;
      }
      closeList();
      para.push(ln);
    }
    flushPara();
    closeList();
    return html.join('');
  }

  function isLayoutFence(code) {
    var trimmed = code.trim();
    return /^(?:size|alignment|align|offset):\s*[^\n]+(?:\n(?:size|alignment|align|offset):\s*[^\n]+)*$/i.test(trimmed);
  }

  function renderHoverMarkdown(md) {
    var sections = String(md || '').split(/\n\s*---\s*\n/);
    var rows = [];
    for (var s = 0; s < sections.length; s++) {
      var part = sections[s].trim();
      if (!part) continue;
      // Split section into alternating prose and fenced code tokens.
      var tokens = [];
      var re = /```([A-Za-z0-9_-]*)[ \t]*\n([\s\S]*?)```/g;
      var last = 0;
      var m;
      while ((m = re.exec(part)) !== null) {
        var before = part.slice(last, m.index).trim();
        if (before) tokens.push({ kind: 'md', text: before });
        tokens.push({ kind: 'code', lang: (m[1] || '').toLowerCase(), code: m[2].replace(/\n$/, '') });
        last = re.lastIndex;
      }
      var rest = part.slice(last).trim();
      if (rest) tokens.push({ kind: 'md', text: rest });

      // Leading code/layout fences act as crisp full-bleed VS Code signature/layout rows;
      // prose and example fences live together in a documentation row.
      var idx = 0;
      while (idx < tokens.length && tokens[idx].kind === 'code') {
        var tk = tokens[idx];
        if (isLayoutFence(tk.code)) {
          var lparts = tk.code.trim().split('\n').map(function (l) {
            return '<span>' + escHtml(l.trim()) + '</span>';
          });
          rows.push('<div class="hover-row hover-layout">' + lparts.join('') + '</div>');
        } else {
          var highlighted = (!tk.lang || tk.lang === 'super-c' || tk.lang === 'superc' || tk.lang === 'spc')
            ? highlightSuperC(tk.code)
            : escHtml(tk.code);
          rows.push('<div class="hover-row hover-row-code"><pre><code>' + highlighted + '</code></pre></div>');
        }
        idx += 1;
      }
      if (idx < tokens.length) {
        var docBuf = [];
        for (; idx < tokens.length; idx++) {
          var t = tokens[idx];
          if (t.kind === 'md') {
            docBuf.push(renderMdProse(t.text));
          } else {
            var exCode = (!t.lang || t.lang === 'super-c' || t.lang === 'superc' || t.lang === 'spc')
              ? highlightSuperC(t.code)
              : escHtml(t.code);
            docBuf.push('<pre class="hover-example"><code>' + exCode + '</code></pre>');
          }
        }
        rows.push('<div class="hover-row hover-md">' + docBuf.join('') + '</div>');
      }
    }
    return rows.join('');
  }

  function showHover(hover, pos) {
    if (!hoverEl || !pos) return;
    var rows = [];
    for (var i = 0; i < currentDiags.length; i++) {
      var d = currentDiags[i];
      if (!d || !d.range || !d.range.start || !d.range.end) continue;
      if (pos.line >= d.range.start.line && pos.line <= d.range.end.line) {
        var inCol = (pos.line > d.range.start.line || pos.character >= d.range.start.character) &&
          (pos.line < d.range.end.line || pos.character <= Math.max(d.range.end.character, d.range.start.character + 1));
        if (inCol) {
          var sev = d.severity || 1;
          var cls = sev === 1 ? 'hover-diag-err' : sev === 2 ? 'hover-diag-warn' : 'hover-diag-info';
          var ic = sev === 1 ? '<span class="prob-icon prob-icon-err" aria-hidden="true">&times;</span>' : sev === 2 ? '<span class="prob-icon prob-icon-warn" aria-hidden="true">&#9650;</span>' : '<span class="prob-icon prob-icon-info" aria-hidden="true">i</span>';
          var codeTag = d.code ? ' [' + d.code + ']' : '';
          var relHtml = '';
          if (d.relatedInformation && d.relatedInformation.length) {
            for (var ri = 0; ri < d.relatedInformation.length; ri++) {
              var info = d.relatedInformation[ri];
              if (!info || !info.location || !info.location.range || !info.location.range.start) continue;
              var rl = info.location.range.start.line + 1;
              var rc = info.location.range.start.character + 1;
              relHtml += '<div style="margin-top:4px;opacity:0.85;font-size:12px">main.spc(' + rl + ', ' + rc + '): ' + escHtml(info.message || '') + '</div>';
            }
          }
          rows.push('<div class="hover-row hover-diag ' + cls + '">' + ic + '<span class="hover-diag-msg">' + escHtml((d.message || '') + codeTag) + relHtml + '</span><span class="hover-diag-src">super-c</span></div>');
        }
      }
    }
    var bodyHtml = '';
    if (hover && hover.contents) {
      var val = typeof hover.contents === 'string' ? hover.contents : (hover.contents.value || '');
      if (val) bodyHtml = renderHoverMarkdown(val);
    }
    if (!rows.length && !bodyHtml) {
      hideHover();
      return;
    }
    hoverEl.innerHTML = rows.join('') + bodyHtml;
    var pt = posToClientCoords(pos.line, pos.character);
    positionPopover(hoverEl, pt.x, pt.y, pt.lh, true);
  }

  function firstLineDetail(detail) {
    if (!detail) return '';
    var s = String(detail).split('\n')[0].trim();
    if (s.length > 56) s = s.slice(0, 55) + '…';
    return s;
  }

  function scoreCompletion(item, prefixLower, prefixRaw) {
    var label = String(item.filterText || item.label || '');
    var lower = label.toLowerCase();
    if (!prefixLower) {
      return { ok: true, score: 0, ranges: [] };
    }
    if (label.indexOf(prefixRaw) === 0) {
      return { ok: true, score: label === prefixRaw ? 0 : 1, ranges: [[0, prefixRaw.length]] };
    }
    if (lower.indexOf(prefixLower) === 0) {
      return { ok: true, score: 5, ranges: [[0, prefixLower.length]] };
    }
    var subIdx = lower.indexOf(prefixLower);
    if (subIdx >= 0) {
      var wordBoundary = subIdx === 0 || label.charAt(subIdx - 1) === '_' || (label.charAt(subIdx) >= 'A' && label.charAt(subIdx) <= 'Z');
      return { ok: true, score: (wordBoundary ? 15 : 25) + subIdx, ranges: [[subIdx, subIdx + prefixLower.length]] };
    }
    var pi = 0;
    var ranges = [];
    for (var li = 0; li < lower.length && pi < prefixLower.length; li++) {
      if (lower.charAt(li) === prefixLower.charAt(pi)) {
        if (ranges.length && ranges[ranges.length - 1][1] === li) ranges[ranges.length - 1][1] = li + 1;
        else ranges.push([li, li + 1]);
        pi += 1;
      }
    }
    if (pi === prefixLower.length) {
      return { ok: true, score: 45 + lower.length, ranges: ranges };
    }
    return { ok: false, score: 9999, ranges: [] };
  }

  function highlightLabelMatches(label, ranges) {
    if (!ranges || !ranges.length) return escHtml(label);
    var out = [];
    var cur = 0;
    for (var i = 0; i < ranges.length; i++) {
      var s = ranges[i][0];
      var e = ranges[i][1];
      if (s > cur) out.push(escHtml(label.slice(cur, s)));
      out.push('<mark class="comp-match">' + escHtml(label.slice(s, e)) + '</mark>');
      cur = e;
    }
    if (cur < label.length) out.push(escHtml(label.slice(cur)));
    return out.join('');
  }

  function filterAndRenderCompletions() {
    if (!compEl || !compRawItems.length) {
      hideComplete();
      return;
    }
    var cur = codeEl.selectionStart;
    if (cur < compStartOff) {
      hideComplete();
      return;
    }
    var prefixRaw = codeEl.value.slice(compStartOff, cur);
    if (/[^A-Za-z0-9_]/.test(prefixRaw)) {
      hideComplete();
      return;
    }
    var prefixLower = prefixRaw.toLowerCase();
    var scored = [];
    for (var i = 0; i < compRawItems.length; i++) {
      var it = compRawItems[i];
      var sc = scoreCompletion(it, prefixLower, prefixRaw);
      if (sc.ok) scored.push({ item: it, score: sc.score, ranges: sc.ranges });
    }
    scored.sort(function (a, b) {
      if (a.score !== b.score) return a.score - b.score;
      var sa = String(a.item.sortText || a.item.label || '');
      var sb = String(b.item.sortText || b.item.label || '');
      return sa < sb ? -1 : sa > sb ? 1 : 0;
    });
    compItems = scored.slice(0, 60);
    if (compItems.length === 0) {
      hideComplete();
      return;
    }
    if (compSel >= compItems.length) compSel = 0;
    renderCompleteMenu();
  }

  function renderCompleteDoc(docEl, entry) {
    if (!docEl) return;
    if (!entry || !entry.item) {
      docEl.hidden = true;
      return;
    }
    var item = entry.item;
    var rows = [];
    if (item.detail) {
      rows.push('<div class="hover-row hover-row-code"><pre><code>' + highlightSuperC(item.detail) + '</code></pre></div>');
    }
    var docVal = '';
    if (item.documentation) {
      docVal = typeof item.documentation === 'string' ? item.documentation : (item.documentation.value || '');
    }
    if (docVal) {
      rows.push(renderHoverMarkdown(docVal));
    }
    if (!rows.length) {
      docEl.hidden = true;
      return;
    }
    docEl.innerHTML = rows.join('');
    docEl.hidden = false;
  }

  function scrollSelectedCompletionIntoView() {
    if (!compListEl || !compRowEls.length) return;
    var row = compRowEls[compSel];
    if (!row) return;
    var top = row.offsetTop;
    var bot = top + row.offsetHeight;
    if (top < compListEl.scrollTop) {
      compListEl.scrollTop = top;
    } else if (bot > compListEl.scrollTop + compListEl.clientHeight) {
      compListEl.scrollTop = bot - compListEl.clientHeight;
    }
  }

  function updateCompleteSelection(nextIdx) {
    if (!compItems.length || !compRowEls.length) return;
    var lim = compItems.length;
    var clamped = ((nextIdx % lim) + lim) % lim;
    if (compRowEls[compSel]) {
      compRowEls[compSel].classList.remove('selected');
      compRowEls[compSel].setAttribute('aria-selected', 'false');
    }
    compSel = clamped;
    if (compRowEls[compSel]) {
      compRowEls[compSel].classList.add('selected');
      compRowEls[compSel].setAttribute('aria-selected', 'true');
    }
    renderCompleteDoc(compDocEl, compItems[compSel]);
    scrollSelectedCompletionIntoView();
  }

  function renderCompleteMenu() {
    if (!compEl || compItems.length === 0) {
      hideComplete();
      return;
    }
    compEl.textContent = '';
    compListEl = document.createElement('div');
    compListEl.className = 'comp-list';
    compDocEl = document.createElement('div');
    compDocEl.className = 'comp-doc';
    compDocEl.hidden = true;
    compRowEls = [];
    for (var i = 0; i < compItems.length; i++) {
      (function (idx, entry) {
        var item = entry.item;
        var row = document.createElement('button');
        row.type = 'button';
        row.tabIndex = -1;
        row.className = 'comp-item' + (idx === compSel ? ' selected' : '');
        row.setAttribute('role', 'option');
        row.setAttribute('aria-selected', idx === compSel ? 'true' : 'false');
        var kinfo = COMP_KINDS[item.kind] || { tag: 's', cls: '' };
        var detStr = firstLineDetail(item.detail);
        var det = detStr ? '<span class="comp-detail">' + escHtml(detStr) + '</span>' : '';
        row.innerHTML = '<span class="comp-kind ' + kinfo.cls + '">' + kinfo.tag + '</span>' +
          '<span class="comp-label">' + highlightLabelMatches(String(item.label || ''), entry.ranges) + '</span>' + det;
        row.addEventListener('mousedown', function (ev) {
          ev.preventDefault();
          applyCompletion(idx);
        });
        row.addEventListener('mousemove', function (ev) {
          if (ev.clientX === lastCompMouseX && ev.clientY === lastCompMouseY) return;
          lastCompMouseX = ev.clientX;
          lastCompMouseY = ev.clientY;
          if (compSel !== idx) updateCompleteSelection(idx);
        });
        compRowEls.push(row);
        compListEl.appendChild(row);
      })(i, compItems[i]);
    }
    compEl.appendChild(compListEl);
    compEl.appendChild(compDocEl);
    renderCompleteDoc(compDocEl, compItems[compSel]);
    var pos = offsetToPos(codeEl.value, compStartOff);
    var pt = posToClientCoords(pos.line, pos.character);
    positionPopover(compEl, pt.x, pt.y, pt.lh, false);
    scrollSelectedCompletionIntoView();
  }

  function applyCompletion(idx) {
    var entry = compItems[idx];
    if (!entry || !entry.item) return;
    recordHistory(true);
    var item = entry.item;
    var rawText = (item.textEdit && typeof item.textEdit.newText === 'string')
      ? item.textEdit.newText
      : (item.insertText || item.label || '');
    var ins = rawText.replace(new RegExp('\\$\\x7b\\d+:([^\\x7d]*)\\x7d', 'g'), '$1').replace(/\$\d+/g, '');
    var cur = codeEl.selectionStart;
    var start = compStartOff;
    var end = cur;
    if (item.textEdit && item.textEdit.range && item.textEdit.range.start && item.textEdit.range.end) {
      start = posToOffset(codeEl.value, item.textEdit.range.start.line, item.textEdit.range.start.character);
      end = posToOffset(codeEl.value, item.textEdit.range.end.line, item.textEdit.range.end.character);
    } else if (start > cur) {
      start = cur;
    }
    codeEl.value = codeEl.value.slice(0, start) + ins + codeEl.value.slice(end);
    var nextPos = start + ins.length;
    codeEl.selectionStart = codeEl.selectionEnd = nextPos;
    recordHistory(true);
    hideComplete();
    onEditorChanged(false);
    codeEl.focus({ preventScroll: true });
    renderCaretAndSelection(true);
    ensureCaretVisible();
  }

  function showSignature(sig) {
    if (!sigEl || !sig || !sig.signatures || sig.signatures.length === 0) {
      hideSig();
      return;
    }
    var sigIdx = sig.activeSignature || 0;
    var activeSig = sig.signatures[sigIdx] || sig.signatures[0];
    var label = activeSig.label || '';
    var activeParam = typeof sig.activeParameter === 'number' ? sig.activeParameter : (activeSig.activeParameter || 0);
    var html = highlightSuperCLine(label);
    var paramDoc = '';
    if (activeSig.parameters && activeSig.parameters[activeParam]) {
      var param = activeSig.parameters[activeParam];
      var pLbl = param.label;
      if (typeof pLbl === 'string' && pLbl) {
        var idx = label.indexOf(pLbl);
        if (idx >= 0) {
          html = highlightSuperCLine(label.slice(0, idx)) +
            '<span class="sig-active">' + escHtml(pLbl) + '</span>' +
            highlightSuperCLine(label.slice(idx + pLbl.length));
        }
      } else if (Array.isArray(pLbl) && pLbl.length === 2) {
        var ps = Math.max(0, Math.min(pLbl[0], label.length));
        var pe = Math.max(ps, Math.min(pLbl[1], label.length));
        html = highlightSuperCLine(label.slice(0, ps)) +
          '<span class="sig-active">' + escHtml(label.slice(ps, pe)) + '</span>' +
          highlightSuperCLine(label.slice(pe));
      }
      if (param.documentation) {
        paramDoc = typeof param.documentation === 'string' ? param.documentation : (param.documentation.value || '');
      }
    }
    var sigDoc = '';
    if (activeSig.documentation) {
      sigDoc = typeof activeSig.documentation === 'string' ? activeSig.documentation : (activeSig.documentation.value || '');
    }
    var idxBadge = sig.signatures.length > 1 ? '<span class="sig-index">' + (sigIdx + 1) + '/' + sig.signatures.length + '</span>' : '';
    var rows = ['<div class="hover-row hover-row-code sig-head">' + idxBadge + '<pre><code>' + html + '</code></pre></div>'];
    if (paramDoc || sigDoc) {
      var docText = paramDoc && sigDoc ? (paramDoc + '\n\n' + sigDoc) : (paramDoc || sigDoc);
      rows.push(renderHoverMarkdown(docText));
    }
    sigEl.innerHTML = rows.join('');
    var pos = offsetToPos(codeEl.value, codeEl.selectionStart);
    var pt = posToClientCoords(pos.line, pos.character);
    positionPopover(sigEl, pt.x, pt.y, pt.lh, true);
  }

  function applyTextEdits(edits) {
    if (!edits || edits.length === 0) return;
    recordHistory(true);
    var text = codeEl.value;
    var sorted = edits.slice().sort(function (a, b) {
      if (a.range.start.line !== b.range.start.line) return b.range.start.line - a.range.start.line;
      return b.range.start.character - a.range.start.character;
    });
    for (var i = 0; i < sorted.length; i++) {
      var ed = sorted[i];
      var s = posToOffset(text, ed.range.start.line, ed.range.start.character);
      var e = posToOffset(text, ed.range.end.line, ed.range.end.character);
      text = text.slice(0, s) + (ed.newText || '') + text.slice(e);
    }
    codeEl.value = text;
    recordHistory(true);
    onEditorChanged(true);
  }

  function scheduleLspSync(immediate) {
    if (!ready || !worker) return;
    if (lspSyncTimer) {
      clearTimeout(lspSyncTimer);
      lspSyncTimer = null;
    }
    var run = function () {
      lspSyncTimer = null;
      lspVersion += 1;
      reqId += 1;
      setLspBadge('LSP · analyzing...', 'lsp-busy');
      postWorker({
        type: 'lsp-sync',
        id: reqId,
        version: lspVersion,
        code: codeEl.value,
        wantTokens: true,
        wantHints: showHints
      });
    };
    if (immediate) run();
    else lspSyncTimer = setTimeout(run, 180);
  }

  function isInsideCommentOrString(text, off) {
    var lineStart = text.lastIndexOf('\n', off - 1) + 1;
    var inStr = 0;
    for (var i = lineStart; i < off; i++) {
      var c = text.charCodeAt(i);
      if (inStr) {
        if (c === 92 && i + 1 < off) { i += 1; continue; }
        if (c === inStr) inStr = 0;
        continue;
      }
      if (c === 47 && i + 1 < off && text.charCodeAt(i + 1) === 47) return true;
      if (c === 34 || c === 39) inStr = c;
    }
    return inStr !== 0;
  }

  function requestCompletion(triggerCtx) {
    if (!ready || !worker) return;
    if (compTimer) { clearTimeout(compTimer); compTimer = null; }
    var cur = codeEl.selectionStart;
    var txt = codeEl.value;
    var start = cur;
    while (start > 0 && /[A-Za-z0-9_]/.test(txt.charAt(start - 1))) start -= 1;
    compStartOff = start;
    var pos = offsetToPos(txt, cur);
    compLine = pos.line;
    compTriggerCtx = triggerCtx || '';
    reqId += 1;
    lastCompReqId = reqId;
    postWorker({ type: 'lsp-complete', id: reqId, code: txt, version: lspVersion, line: pos.line, character: pos.character });
  }

  function scheduleCompletion(delayMs, triggerCtx) {
    if (!ready || !worker) return;
    if (compTimer) clearTimeout(compTimer);
    if (!delayMs) {
      requestCompletion(triggerCtx);
      return;
    }
    compTimer = setTimeout(function () {
      compTimer = null;
      requestCompletion(triggerCtx);
    }, delayMs);
  }

  function requestSignature() {
    if (!ready || !worker) return;
    var pos = offsetToPos(codeEl.value, codeEl.selectionStart);
    reqId += 1;
    lastSigReqId = reqId;
    postWorker({ type: 'lsp-sig', id: reqId, code: codeEl.value, version: lspVersion, line: pos.line, character: pos.character });
  }

  function requestDefinition(pos) {
    if (!ready || !worker) return;
    reqId += 1;
    lastDefReqId = reqId;
    postWorker({ type: 'lsp-def', id: reqId, code: codeEl.value, version: lspVersion, line: pos.line, character: pos.character });
  }

  function shiftCachedLspOverlays(oldText, newText) {
    if (oldText === newText) return;
    if ((!currentSemTokens || currentSemTokens.length < 5) && (!currentHints || !currentHints.length)) return;
    var oldLen = oldText.length;
    var newLen = newText.length;
    var minLen = Math.min(oldLen, newLen);
    var prefix = 0;
    while (prefix < minLen && oldText.charCodeAt(prefix) === newText.charCodeAt(prefix)) prefix += 1;
    var suffix = 0;
    while (suffix < minLen - prefix && oldText.charCodeAt(oldLen - 1 - suffix) === newText.charCodeAt(newLen - 1 - suffix)) suffix += 1;
    var oldEndOff = oldLen - suffix;
    var newEndOff = newLen - suffix;
    var oldStart = offsetToPos(oldText, prefix);
    var oldEnd = offsetToPos(oldText, oldEndOff);
    var newEnd = offsetToPos(newText, newEndOff);
    var dLine = newEnd.line - oldEnd.line;

    if (currentSemTokens && currentSemTokens.length >= 5) {
      var shifted = [];
      var tl = 0;
      var tc = 0;
      var prevL = 0;
      var prevC = 0;
      for (var i = 0; i + 4 < currentSemTokens.length; i += 5) {
        var dl = currentSemTokens[i];
        var dc = currentSemTokens[i + 1];
        var len = currentSemTokens[i + 2];
        var ttype = currentSemTokens[i + 3];
        var tmod = currentSemTokens[i + 4];
        tl += dl;
        tc = dl === 0 ? tc + dc : dc;
        var nl = tl;
        var nc = tc;
        var before = tl < oldStart.line || (tl === oldStart.line && tc + len <= oldStart.character);
        var after = tl > oldEnd.line || (tl === oldEnd.line && tc >= oldEnd.character);
        if (!before && !after) continue;
        if (after) {
          if (tl === oldEnd.line) {
            nl = newEnd.line;
            nc = newEnd.character + (tc - oldEnd.character);
          } else {
            nl = tl + dLine;
          }
        }
        if (nl < 0 || nc < 0) continue;
        var outDl = nl - prevL;
        var outDc = outDl === 0 ? nc - prevC : nc;
        shifted.push(outDl, outDc, len, ttype, tmod);
        prevL = nl;
        prevC = nc;
      }
      currentSemTokens = shifted;
    }

    if (currentHints && currentHints.length) {
      var nextHints = [];
      for (var hi = 0; hi < currentHints.length; hi++) {
        var h = currentHints[hi];
        if (!h || !h.position) continue;
        var hl = h.position.line;
        var hc = typeof h.position.character === 'number' ? h.position.character : 0;
        var hBefore = hl < oldStart.line || (hl === oldStart.line && hc <= oldStart.character);
        var hAfter = hl > oldEnd.line || (hl === oldEnd.line && hc >= oldEnd.character);
        if (!hBefore && !hAfter) continue;
        var nhl = hl;
        var nhc = hc;
        if (hAfter && !hBefore) {
          if (hl === oldEnd.line) {
            nhl = newEnd.line;
            nhc = newEnd.character + (hc - oldEnd.character);
          } else {
            nhl = hl + dLine;
          }
        }
        nextHints.push({ position: { line: nhl, character: nhc }, label: h.label, kind: h.kind });
      }
      currentHints = nextHints;
    }
  }

  function primaryExecMode() {
    var txt = codeEl ? codeEl.value : '';
    var hasMain = /(?:^|\n)\s*(?:pub\s+)?fn\s+main\s*\x28/.test(txt);
    if (!hasMain && /(?:^|\n)\s*@test\b/.test(txt)) return 'test';
    if (!hasMain && /(?:^|\n)\s*@bench\b/.test(txt)) return 'bench';
    return 'run';
  }

  function syncTestBenchButtons() {
    var txt = codeEl ? codeEl.value : '';
    var hasTest = /(?:^|\n)\s*@test\b/.test(txt);
    var hasBench = /(?:^|\n)\s*@bench\b/.test(txt);
    var prim = primaryExecMode();
    if (btnTest) {
      btnTest.hidden = !hasTest;
      btnTest.classList.toggle('btn-primary', prim === 'test');
    }
    if (btnBench) {
      btnBench.hidden = !hasBench;
      btnBench.classList.toggle('btn-primary', prim === 'bench');
    }
    if (btnRun) {
      btnRun.classList.toggle('btn-primary', prim === 'run');
    }
  }

  function onEditorChanged(immediateSync) {
    syncTestBenchButtons();
    shiftCachedLspOverlays(lastSyncedCode, codeEl.value);
    lastSyncedCode = codeEl.value;
    if (!ready && (!currentHints || !currentHints.length)) currentHints = [];
    renderEditorOverlay();
    scheduleLspSync(immediateSync);
  }

  function switchTab(name, skipAutoRun) {
    activeTab = name;
    for (var i = 0; i < tabs.length; i++) {
      var active = tabs[i].getAttribute('data-tab') === name;
      tabs[i].classList.toggle('active', active);
      tabs[i].setAttribute('aria-selected', active ? 'true' : 'false');
    }
    outputEl.hidden = name !== 'output';
    if (problemsEl) problemsEl.hidden = name !== 'problems';
    if (hotspotEl) hotspotEl.hidden = name !== 'hotspot';
    if (inspectPanelEl) inspectPanelEl.hidden = name !== 'inspect';
    gbHoverLine = 0;
    renderCaretAndSelection(false);
    if (skipAutoRun) return;
    if (name === 'inspect') {
      if (!inspectData || inspectKey !== currentInspectKey()) {
        if (ready && !busy) runAction('inspect');
        else pendingTabAction = 'inspect';
      }
    } else if (name === 'hotspot') {
      if (hotspotKey !== codeEl.value) {
        if (ready && !busy) runAction('hotspot');
        else pendingTabAction = 'hotspot';
      }
    } else {
      pendingTabAction = '';
    }
  }

  for (var sb = 0; sb < stageBtns.length; sb++) {
    stageBtns[sb].addEventListener('click', function () {
      setInspectStage(this.getAttribute('data-stage'));
    });
  }

  for (var t = 0; t < tabs.length; t++) {
    tabs[t].addEventListener('click', function () {
      switchTab(this.getAttribute('data-tab'));
    });
  }

  if (lspBadgeEl) {
    lspBadgeEl.addEventListener('click', function () {
      switchTab('problems');
    });
  }

  if (btnHints) {
    btnHints.addEventListener('click', function () {
      showHints = !showHints;
      btnHints.classList.toggle('active', showHints);
      if (showHints && ready) scheduleLspSync(true);
      else renderEditorOverlay();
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

  function postWorker(msg, transfer) {
    if (!workerPort) return;
    if (transfer && transfer.length) workerPort.postMessage(msg, transfer);
    else workerPort.postMessage(msg);
  }

  function applyExampleSnapshot(name, force) {
    if ((!force && lspReady) || !exampleSnapshots || !name) return;
    var snap = exampleSnapshots[name];
    if (!snap || codeEl.value !== EXAMPLES[name]) return;
    currentDiags = Array.isArray(snap.diagnostics) ? snap.diagnostics : [];
    if (Array.isArray(snap.semanticTokens)) currentSemTokens = snap.semanticTokens;
    if (Array.isArray(snap.inlayHints)) currentHints = snap.inlayHints;
    lastSyncedCode = codeEl.value;
    renderEditorOverlay();
    renderProblems();
  }

  function loadExampleSnapshots() {
    if (window.location.protocol === 'file:' || shell.getAttribute('data-bundled') !== 'true') return;
    if (cachedExampleSnapshots) {
      exampleSnapshots = cachedExampleSnapshots;
      var ck = exampleEl ? exampleEl.value : 'hello';
      if (codeEl.value === EXAMPLES[ck]) applyExampleSnapshot(ck);
      return;
    }
    fetch('play/examples-lsp.json').then(function (r) {
      return r.ok ? r.json() : null;
    }).then(function (data) {
      if (!data) return;
      cachedExampleSnapshots = data;
      if (!mounted) return;
      exampleSnapshots = data;
      var k = exampleEl ? exampleEl.value : 'hello';
      if (codeEl.value === EXAMPLES[k]) applyExampleSnapshot(k);
    }).catch(function () {});
  }

  function loadInitialCode() {
    loadExampleSnapshots();
    var h = window.location.hash || '';
    if (h.indexOf('#code=') === 0) {
      var decoded = decodeShare(h.slice(6));
      if (decoded !== null) {
        codeEl.value = decoded;
        resetHistory();
        renderEditorOverlay();
        return;
      }
    }
    try {
      var saved = sessionStorage.getItem('sc_play_snippet');
      if (saved) {
        sessionStorage.removeItem('sc_play_snippet');
        codeEl.value = saved;
        resetHistory();
        renderEditorOverlay();
        return;
      }
    } catch (_) {}
    codeEl.value = EXAMPLES.hello;
    lastSyncedCode = codeEl.value;
    resetHistory();
    renderEditorOverlay();
  }

  function startWorker() {
    if (window.location.protocol === 'file:') {
      setStatus('HTTP required for WebAssembly Worker', 'status-warn');
      setLspBadge('LSP · offline', 'lsp-warn');
      showBanner('Browsers restrict Web Workers and Wasm fetch on file:// URLs. Serve this folder locally: python3 -m http.server -d . 8000');
      loaderEl.hidden = false;
      setBusy(false);
      return;
    }
    var workerUrl = shell.getAttribute('data-worker') || 'play-worker.js';
    function onWorkerMessage(ev) {
      if (!mounted) return;
      var msg = ev.data || {};
      if (msg.id && String(msg.id).indexOf('s_') === 0) return;
      if (msg.type === 'prewarmed') return;
      if (msg.type === 'ready') {
        ready = true;
        loaderEl.hidden = true;
        showBanner('');
        setStatus('Ready (Wasm, ' + msg.stdFiles + ' std files)', 'status-ok');
        setBusy(false);
        scheduleLspSync(true);
      } else if (msg.type === 'not-bundled') {
        ready = false;
        loaderEl.hidden = false;
        setStatus('Wasm bundle not staged', 'status-warn');
        setLspBadge('LSP · offline', 'lsp-warn');
        setBusy(false);
      } else if (msg.type === 'status') {
        setStatus(msg.text || 'Working...', 'status-busy');
      } else if (msg.type === 'lsp-sync') {
        if (msg.version !== lspVersion) return;
        lspReady = true;
        currentDiags = Array.isArray(msg.diagnostics) ? msg.diagnostics : [];
        if (Array.isArray(msg.semanticTokens)) currentSemTokens = msg.semanticTokens;
        if (Array.isArray(msg.inlayHints)) currentHints = msg.inlayHints;
        lastSyncedCode = codeEl.value;
        renderEditorOverlay();
        renderProblems();
        if (!warmedOnce && ready && workerPort) {
          warmedOnce = true;
          postWorker({ type: 'warmup', code: codeEl.value, opts: getCompilerOpts() });
        }
      } else if (msg.type === 'warmed') {
        if (!busy && msg.ok && metricsEl && !metricsEl.textContent) {
          metricsEl.textContent = 'warmed in ' + msg.compileMs + ' ms';
        }
      } else if (msg.type === 'lsp-hover') {
        if (msg.id !== lastHoverReqId || !lastHoverCoord) return;
        showHover(msg.hover, lastHoverCoord);
      } else if (msg.type === 'lsp-complete') {
        if (msg.id !== lastCompReqId) return;
        compRawItems = Array.isArray(msg.items) ? msg.items : [];
        compSel = 0;
        filterAndRenderCompletions();
      } else if (msg.type === 'lsp-sig') {
        if (msg.id !== lastSigReqId) return;
        showSignature(msg.sig);
      } else if (msg.type === 'lsp-def') {
        if (msg.id !== lastDefReqId) return;
        var loc = msg.location;
        if (!loc) {
          setStatus('No definition found at cursor', 'status-warn');
          return;
        }
        if (Array.isArray(loc)) loc = loc[0];
        if (!loc || !loc.uri) {
          setStatus('No definition found at cursor', 'status-warn');
          return;
        }
        if (loc.uri === 'file:///work/main.spc') {
          jumpToRange(loc.range);
          setStatus('Jumped to line ' + (loc.range.start.line + 1), 'status-ok');
        } else {
          var p = loc.uri.replace(/^file:\/\//, '');
          var lineNo = loc.range && loc.range.start ? (loc.range.start.line + 1) : 1;
          setStatus('Defined in ' + p + ':' + lineNo, 'status-ok');
        }
      } else if (msg.type === 'lsp-fmt') {
        if (msg.id !== lastFmtReqId) return;
        setBusy(false);
        if (Array.isArray(msg.edits) && msg.edits.length > 0) {
          applyTextEdits(msg.edits);
          setStatus('Formatted in ' + msg.ms + ' ms', 'status-ok');
        } else if (Array.isArray(msg.edits)) {
          setStatus('Already formatted (' + msg.ms + ' ms)', 'status-ok');
        } else {
          runAction('fmt-cli');
        }
      } else if (msg.type === 'result') {
        setBusy(false);
        var mode = msg.mode;
        if (mode === 'fmt') {
          if (msg.exitCode === 0 && typeof msg.formatted === 'string') {
            recordHistory(true);
            codeEl.value = msg.formatted;
            recordHistory(true);
            onEditorChanged(true);
            setStatus('Formatted in ' + msg.compileMs + ' ms', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Format failed.').trim();
            setStatus('Format failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'emit-c') {
          var cfiles = Array.isArray(msg.emittedCFiles) ? msg.emittedCFiles : [];
          if (msg.exitCode === 0 && cfiles.length > 0) {
            var tarBytes = buildTarArchive(cfiles, 'super-c-c11');
            var blob = new Blob([tarBytes], { type: 'application/x-tar' });
            var url = URL.createObjectURL(blob);
            var a = document.createElement('a');
            a.href = url;
            a.download = 'super-c-c11.tar';
            document.body.appendChild(a);
            a.click();
            document.body.removeChild(a);
            setTimeout(function () { URL.revokeObjectURL(url); }, 1000);
            metricsEl.textContent = 'C11 archive · ' + cfiles.length + ' files · ' + msg.compileMs + ' ms';
            setStatus('Downloaded super-c-c11.tar (' + cfiles.length + ' files)', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Download C11 failed.').trim();
            setStatus('Download C11 failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'test') {
        var tCachePath = '/tmp/cache/.play_test/' + hashCodeText(code || '') + '.wasm';
        var tBytes = fs.readBytes(tCachePath);
        var tCached = !!(tBytes && tBytes.length > 8);
        var tCompileMs = 0;
        var tCompErr = '';
        if (!tCached) {
          fs.mkdirp('/tmp/cache/.play_build_test');
          fs.nodes.delete('/work/test.wasm');
          var rt = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'test', '--target=wasm', '--no-run', '--jobs=1', '--out-dir=/tmp/cache/.play_build_test', '-O2', '-o', '/work/test.wasm', '/work/main.spc'],
            baseEnv
          );
          tCompileMs = Date.now() - t0;
          if (rt.exitCode !== 0) {
            return {
              mode: 'test',
              exitCode: rt.exitCode,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr),
              compileMs: tCompileMs
            };
          }
          tBytes = fs.readBytes('/work/test.wasm');
          if (!tBytes || tBytes.length <= 8) {
            return {
              mode: 'test',
              exitCode: 1,
              stdout: stripWorkPrefix(rt.stdout),
              stderr: stripWorkPrefix(rt.stderr) + '\nplayground: compiler did not emit /work/test.wasm',
              compileMs: tCompileMs
            };
          }
          tCompErr = stripWorkPrefix(rt.stderr);
          fs.mkdirp('/tmp/cache/.play_test');
          fs.writeBytes(tCachePath, new Uint8Array(tBytes));
        }
        var tt1 = Date.now();
        var testMod = new WebAssembly.Module(tBytes);
        var testFs = new MemFS();
        testFs.mkdirp('/work');
        testFs.mkdirp('/tmp');
        var trr = runWasmSync(testMod, testFs, ['__tests'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'test',
          cached: tCached,
          exitCode: trr.exitCode,
          stdout: trr.stdout,
          stderr: (tCompErr ? tCompErr + '\n' : '') + trr.stderr,
          compileMs: tCompileMs,
          runMs: Date.now() - tt1
        };
      }
      if (mode === 'bench') {
        var bCachePath = '/tmp/cache/.play_bench/' + hashCodeText(code || '') + '.wasm';
        var bBytes = fs.readBytes(bCachePath);
        var bCached = !!(bBytes && bBytes.length > 8);
        var bCompileMs = 0;
        var bCompErr = '';
        if (!bCached) {
          fs.mkdirp('/tmp/cache/.play_build_bench');
          fs.nodes.delete('/work/bench.wasm');
          var rbn = runWasmSync(
            compilerModule,
            fs,
            ['super-c', 'bench', '--target=wasm', '--no-run', '--profile=release', '--jobs=1', '--out-dir=/tmp/cache/.play_build_bench', '-o', '/work/bench.wasm', '/work/main.spc'],
            baseEnv
          );
          bCompileMs = Date.now() - t0;
          if (rbn.exitCode !== 0) {
            return {
              mode: 'bench',
              exitCode: rbn.exitCode,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr),
              compileMs: bCompileMs
            };
          }
          bBytes = fs.readBytes('/work/bench.wasm');
          if (!bBytes || bBytes.length <= 8) {
            return {
              mode: 'bench',
              exitCode: 1,
              stdout: stripWorkPrefix(rbn.stdout),
              stderr: stripWorkPrefix(rbn.stderr) + '\nplayground: compiler did not emit /work/bench.wasm',
              compileMs: bCompileMs
            };
          }
          bCompErr = stripWorkPrefix(rbn.stderr);
          fs.mkdirp('/tmp/cache/.play_bench');
          fs.writeBytes(bCachePath, new Uint8Array(bBytes));
        }
        var bt1 = Date.now();
        var benchMod = new WebAssembly.Module(bBytes);
        var benchFs = new MemFS();
        benchFs.mkdirp('/work');
        benchFs.mkdirp('/tmp');
        var brr = runWasmSync(benchMod, benchFs, ['bench'], ['HOME=/work', 'TMPDIR=/tmp']);
        return {
          mode: 'bench',
          cached: bCached,
          exitCode: brr.exitCode,
          stdout: brr.stdout,
          stderr: (bCompErr ? bCompErr + '\n' : '') + brr.stderr,
          compileMs: bCompileMs,
          runMs: Date.now() - bt1
        };
      }
      if (mode === 'hotspot') {
          var hsText = [msg.stdout, msg.stderr].filter(Boolean).join('\n').trim();
          if (msg.exitCode === 0 && hsText) {
            hotspotKey = msg.hotspotKey || codeEl.value;
            if (hotspotEl) hotspotEl.textContent = hsText;
            switchTab('hotspot', true);
            metricsEl.textContent = 'hotspot ' + msg.compileMs + ' ms';
            setStatus('Hotspot analysis ready', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = hsText || 'Hotspot analysis failed.';
            metricsEl.textContent = 'hotspot ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
            setStatus('Hotspot failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        if (mode === 'inspect') {
          if (msg.exitCode === 0 && msg.inspect) {
            inspectKey = msg.inspectKey || currentInspectKey();
            renderInspectResult(msg.inspect);
            switchTab('inspect', true);
            var insTiming = msg.cached ? 'cached (0 ms)' : (msg.compileMs + ' ms');
            metricsEl.textContent = insTiming;
            setStatus('Inspection ready', 'status-ok');
          } else {
            switchTab('output');
            outputEl.textContent = (msg.stderr || msg.stdout || 'Inspection failed.').trim();
            metricsEl.textContent = 'inspect ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
            setStatus('Inspect failed (exit ' + msg.exitCode + ')', 'status-err');
          }
          return;
        }
        switchTab('output');
        var parts = [];
        if (msg.stdout) parts.push(msg.stdout);
        if (msg.stderr) parts.push(msg.stderr);
        if (parts.length === 0) {
          if (mode === 'lint' && msg.exitCode === 0) {
            parts.push('No lint warnings.');
          } else {
            parts.push(msg.exitCode === 0 ? '(no output)' : 'Exited with status ' + msg.exitCode);
          }
        }
        outputEl.textContent = parts.join(parts.length > 1 && !parts[0].endsWith('\n') ? '\n' : '');
        if (mode === 'run' || mode === 'test' || mode === 'bench') {
          var timing = msg.cached ? 'cached (0 ms)' : ('compile ' + msg.compileMs + ' ms');
          if (typeof msg.runMs === 'number') timing += ' · run ' + msg.runMs + ' ms';
          metricsEl.textContent = timing + ' · exit ' + msg.exitCode;
        } else if (mode === 'lint') {
          metricsEl.textContent = 'lint ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
        } else {
          metricsEl.textContent = 'check ' + msg.compileMs + ' ms · exit ' + msg.exitCode;
        }
        if (mode === 'lint') {
          setStatus(msg.exitCode === 0 ? 'Lint clean' : 'Lint warnings (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-warn');
        } else if (mode === 'test') {
          setStatus(msg.exitCode === 0 ? 'Tests passed' : 'Tests failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
        } else if (mode === 'bench') {
          setStatus(msg.exitCode === 0 ? 'Bench finished' : 'Bench failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
        } else {
          setStatus(msg.exitCode === 0 ? 'Success' : 'Failed (exit ' + msg.exitCode + ')', msg.exitCode === 0 ? 'status-ok' : 'status-err');
        }
      } else if (msg.type === 'error') {
        setBusy(false);
        switchTab('output');
        outputEl.textContent = 'Error: ' + (msg.error || 'Unknown error');
        setStatus('Error', 'status-err');
      }
    }
    var preferDedicated = typeof window !== 'undefined' && window.crossOriginIsolated;
    try {
      if (SC_CODE && typeof SC_CODE.acquireWorker === 'function') {
        workerHandle = SC_CODE.acquireWorker(workerUrl, onWorkerMessage);
        workerPort = workerHandle;
      } else if (!preferDedicated && typeof SharedWorker === 'function') {
        worker = new SharedWorker(workerUrl);
        workerPort = worker.port;
        workerPort.onmessage = onWorkerMessage;
        workerPort.start();
      } else {
        worker = new Worker(workerUrl);
        workerPort = worker;
        workerPort.onmessage = onWorkerMessage;
      }
    } catch (err) {
      try {
        worker = new Worker(workerUrl);
        workerPort = worker;
        workerPort.onmessage = onWorkerMessage;
      } catch (err2) {
        setStatus('Worker unavailable', 'status-err');
        showBanner('Could not start playground worker: ' + String(err2 || err));
        loaderEl.hidden = false;
        return;
      }
    }
    postWorker({ type: 'init', bundled: shell.getAttribute('data-bundled') === 'true', baseUrl: '' });
  }

  function runAction(mode) {
    if (!ready || busy || !workerPort) return;
    hideComplete();
    hideHover();
    hideSig();
    if (mode === 'run' || mode === 'test' || mode === 'bench' || mode === 'check' || mode === 'lint' || mode === 'fmt') {
      lastOutputMode = mode;
    }
    if (mode === 'fmt' && lspReady) {
      setBusy(true);
      reqId += 1;
      lastFmtReqId = reqId;
      setStatus('Formatting...', 'status-busy');
      postWorker({ type: 'lsp-fmt', id: reqId, code: codeEl.value, version: lspVersion });
      return;
    }
    var actualMode = mode === 'fmt-cli' ? 'fmt' : mode;
    setBusy(true);
    reqId += 1;
    metricsEl.textContent = '';
    var statusLabel = actualMode === 'run'
      ? 'Compiling & running...'
      : actualMode === 'test'
        ? 'Compiling & running tests...'
        : actualMode === 'bench'
          ? 'Benchmaxxing...'
          : actualMode === 'inspect'
            ? 'Inspecting IR & machine code...'
            : actualMode === 'check'
              ? 'Checking...'
              : actualMode === 'lint'
                ? 'Linting...'
                : actualMode === 'hotspot'
                  ? 'Analyzing hotspots...'
                  : actualMode === 'emit-c'
                    ? 'Building C11 archive...'
                    : 'Formatting...';
    setStatus(statusLabel, 'status-busy');
    postWorker({
      type: 'exec',
      id: reqId,
      mode: actualMode,
      code: codeEl.value,
      opts: actualMode === 'inspect' ? getCompilerOpts() : null,
      inspectKey: actualMode === 'inspect' ? currentInspectKey() : '',
      hotspotKey: actualMode === 'hotspot' ? codeEl.value : ''
    });
  }

  codeEl.addEventListener('input', function () {
    hideHover();
    var cur = codeEl.selectionStart;
    var txt = codeEl.value;
    var ch = cur > 0 ? txt.charAt(cur - 1) : '';
    recordHistory(ch === '\n' || ch === ' ' || ch === ';' || ch === '\x7d');
    onEditorChanged(false);
    renderCaretAndSelection(true);
    ensureCaretVisible();
    var prev2 = cur > 1 ? txt.slice(cur - 2, cur) : '';
    if (isInsideCommentOrString(txt, cur)) {
      hideComplete();
    } else if (ch === '.' || prev2 === '::' || ch === '@' || ch === '\'') {
      scheduleCompletion(0, prev2 === '::' ? '::' : ch);
    } else if (/[A-Za-z0-9_]/.test(ch)) {
      var wordStart = cur;
      while (wordStart > 0 && /[A-Za-z0-9_]/.test(txt.charAt(wordStart - 1))) wordStart -= 1;
      var firstCh = txt.charAt(wordStart);
      if (/[A-Za-z_]/.test(firstCh)) {
        var curPos = offsetToPos(txt, cur);
        if (!compEl.hidden && compRawItems.length > 0 && compStartOff === wordStart && compLine === curPos.line) {
          filterAndRenderCompletions();
        } else {
          scheduleCompletion(50, 'ident');
        }
      } else {
        hideComplete();
      }
    } else {
      hideComplete();
    }
    if (ch === '\x28' || ch === ',' || ch === '<') {
      requestSignature();
    } else if (ch === '\x29' || ch === '>' || ch === '\n' || ch === ';') {
      hideSig();
    }
  });

  function updateCtrlHoverLink(clientX, clientY) {
    if (!ctrlKeyDown) {
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      return;
    }
    var pos = clientToPos(clientX, clientY, false);
    if (!pos) {
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      return;
    }
    var lines = codeEl.value.split('\n');
    var lt = lines[pos.line] || '';
    if (pos.character >= lt.length || !/[A-Za-z0-9_]/.test(lt.charAt(pos.character))) {
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      return;
    }
    var wb = wordBoundsAt(lt, pos.character);
    if (!ctrlHoverLink || ctrlHoverLink.line !== pos.line || ctrlHoverLink.start !== wb.start || ctrlHoverLink.end !== wb.end) {
      ctrlHoverLink = { line: pos.line, start: wb.start, end: wb.end };
      renderCaretAndSelection(false);
    }
  }

  if (editorStage) {
    editorStage.addEventListener('scroll', function () {
      syncScroll();
      hideHover();
      hideComplete();
      hideSig();
    });

    editorStage.addEventListener('mousemove', function (ev) {
      if (dragState) return;
      updateCtrlHoverLink(ev.clientX, ev.clientY);
      if (!ready || !worker || !lspReady) return;
      if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
      if (hoverTimer) clearTimeout(hoverTimer);
      var cx = ev.clientX;
      var cy = ev.clientY;
      hoverTimer = setTimeout(function () {
        hoverTimer = null;
        var pos = clientToPos(cx, cy, false);
        if (!pos) { scheduleHideHover(); return; }
        if (lastHoverCoord && lastHoverCoord.line === pos.line && lastHoverCoord.character === pos.character && hoverEl && !hoverEl.hidden) {
          return;
        }
        lastHoverCoord = pos;
        reqId += 1;
        lastHoverReqId = reqId;
        postWorker({ type: 'lsp-hover', id: reqId, code: codeEl.value, version: lspVersion, line: pos.line, character: pos.character });
      }, 240);
    });

    editorStage.addEventListener('mouseleave', function () {
      if (hoverTimer) { clearTimeout(hoverTimer); hoverTimer = null; }
      if (ctrlHoverLink) { ctrlHoverLink = null; renderCaretAndSelection(false); }
      scheduleHideHover();
    });

    editorStage.addEventListener('mousedown', function (ev) {
      if (ev.button !== 0) return;
      if (ev.ctrlKey || ev.metaKey) {
        var dpos = clientToPos(ev.clientX, ev.clientY, false);
        if (dpos) {
          ev.preventDefault();
          hideComplete();
          hideHover();
          suppressNextContextMenu = true;
          setTimeout(function () { suppressNextContextMenu = false; }, 400);
          requestDefinition(dpos);
          return;
        }
      }
      ev.preventDefault();
      hideComplete();
      hideSig();
      var pos = clientToPos(ev.clientX, ev.clientY, true);
      if (!pos) return;
      var text = codeEl.value;
      var lines = text.split('\n');
      var off = posToOffset(text, pos.line, pos.character);
      codeEl.focus({ preventScroll: true });
      if (ev.detail >= 3) {
        var ls = posToOffset(text, pos.line, 0);
        var le = posToOffset(text, pos.line, (lines[pos.line] || '').length);
        if (le < text.length && text.charCodeAt(le) === 10) le += 1;
        codeEl.setSelectionRange(ls, le, 'forward');
        dragState = { mode: 'line', anchorStart: ls, anchorEnd: le };
      } else if (ev.detail === 2) {
        var wb = wordBoundsAt(lines[pos.line] || '', pos.character);
        var ws = posToOffset(text, pos.line, wb.start);
        var we = posToOffset(text, pos.line, wb.end);
        codeEl.setSelectionRange(ws, we, 'forward');
        dragState = { mode: 'word', anchorStart: ws, anchorEnd: we };
      } else if (ev.shiftKey) {
        var anchor = (codeEl.selectionDirection === 'backward') ? codeEl.selectionEnd : codeEl.selectionStart;
        if (off >= anchor) codeEl.setSelectionRange(anchor, off, 'forward');
        else codeEl.setSelectionRange(off, anchor, 'backward');
        dragState = { mode: 'char', anchorStart: anchor, anchorEnd: anchor };
      } else {
        codeEl.setSelectionRange(off, off, 'none');
        dragState = { mode: 'char', anchorStart: off, anchorEnd: off };
      }
      renderCaretAndSelection(true);
    });

    editorStage.addEventListener('contextmenu', function (ev) {
      if (suppressNextContextMenu) {
        ev.preventDefault();
        suppressNextContextMenu = false;
      }
    });
  }

    addGlobal(window, 'mousemove', function (ev) {
    if (!dragState) return;
    var pos = clientToPos(ev.clientX, ev.clientY, true);
    if (!pos) return;
    var text = codeEl.value;
    var lines = text.split('\n');
    var s, e, dir;
    if (dragState.mode === 'line') {
      var ls = posToOffset(text, pos.line, 0);
      var le = posToOffset(text, pos.line, (lines[pos.line] || '').length);
      if (le < text.length && text.charCodeAt(le) === 10) le += 1;
      if (ls < dragState.anchorStart) { s = ls; e = dragState.anchorEnd; dir = 'backward'; }
      else { s = dragState.anchorStart; e = Math.max(le, dragState.anchorEnd); dir = 'forward'; }
    } else if (dragState.mode === 'word') {
      var wb = wordBoundsAt(lines[pos.line] || '', pos.character);
      var ws = posToOffset(text, pos.line, wb.start);
      var we = posToOffset(text, pos.line, wb.end);
      if (ws < dragState.anchorStart) { s = ws; e = dragState.anchorEnd; dir = 'backward'; }
      else { s = dragState.anchorStart; e = Math.max(we, dragState.anchorEnd); dir = 'forward'; }
    } else {
      var off = posToOffset(text, pos.line, pos.character);
      if (off < dragState.anchorStart) { s = off; e = dragState.anchorStart; dir = 'backward'; }
      else { s = dragState.anchorStart; e = off; dir = 'forward'; }
    }
    codeEl.setSelectionRange(s, e, dir);
    renderCaretAndSelection(true);
  });

  addGlobal(window, 'mouseup', function () {
    dragState = null;
  });

  addGlobal(window, 'scroll', function () {
    hideHover();
    hideComplete();
    hideSig();
  }, { passive: true });

  addGlobal(window, 'resize', function () {
    charMetrics = null;
    measureInlayHints();
    renderCaretAndSelection(false);
  });

  codeEl.addEventListener('focus', function () {
    renderCaretAndSelection(true);
  });

  codeEl.addEventListener('blur', function () {
    renderCaretAndSelection(false);
    setTimeout(function () {
      hideComplete();
      hideSig();
    }, 150);
  });

  addGlobal(document, 'selectionchange', function () {
    if (document.activeElement === codeEl) {
      renderCaretAndSelection(false);
    }
  });

  if (hoverEl) {
    hoverEl.addEventListener('mouseenter', function () {
      hoverPointerInside = true;
      if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
    });
    hoverEl.addEventListener('mouseleave', function () {
      hoverPointerInside = false;
      scheduleHideHover();
    });
  }

  addGlobal(window, 'keydown', function (ev) {
    if (ev.key === 'Control' || ev.key === 'Meta') {
      ctrlKeyDown = true;
      if (editorStage) editorStage.classList.add('ctrl-link-mode');
    }
  });

  addGlobal(window, 'keyup', function (ev) {
    if (ev.key === 'Control' || ev.key === 'Meta') {
      ctrlKeyDown = false;
      ctrlHoverLink = null;
      if (editorStage) editorStage.classList.remove('ctrl-link-mode');
      renderCaretAndSelection(false);
    }
  });

  addGlobal(window, 'blur', function () {
    ctrlKeyDown = false;
    ctrlHoverLink = null;
    dragState = null;
    if (editorStage) editorStage.classList.remove('ctrl-link-mode');
    renderCaretAndSelection(false);
  });

  function handleCompleteKeydown(ev) {
    if (compEl.hidden || compItems.length === 0) return false;
    var lim = compItems.length;
    if (ev.key === 'ArrowDown') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(compSel + 1);
      return true;
    }
    if (ev.key === 'ArrowUp') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(compSel - 1);
      return true;
    }
    if (ev.key === 'PageDown') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(Math.min(lim - 1, compSel + 8));
      return true;
    }
    if (ev.key === 'PageUp') {
      ev.preventDefault();
      ev.stopPropagation();
      updateCompleteSelection(Math.max(0, compSel - 8));
      return true;
    }
    if (ev.key === 'Enter' || ev.key === 'Tab') {
      ev.preventDefault();
      ev.stopPropagation();
      applyCompletion(compSel);
      return true;
    }
    if (ev.key === 'Escape') {
      ev.preventDefault();
      ev.stopPropagation();
      hideComplete();
      return true;
    }
    return false;
  }

  if (compEl) {
    compEl.addEventListener('keydown', function (ev) {
      if (handleCompleteKeydown(ev)) codeEl.focus();
    });
  }

  codeEl.addEventListener('keydown', function (ev) {
    if (handleCompleteKeydown(ev)) return;
    if ((ev.ctrlKey || ev.metaKey) && !ev.altKey) {
      var k = ev.key.toLowerCase();
      if (k === 'z' && !ev.shiftKey) {
        ev.preventDefault();
        performUndo();
        return;
      }
      if (k === 'y' || (k === 'z' && ev.shiftKey)) {
        ev.preventDefault();
        performRedo();
        return;
      }
    }
    if (ev.key === 'Escape') {
      hideHover();
      hideSig();
      hideComplete();
      return;
    }
    if ((ev.ctrlKey && ev.code === 'Space') || (ev.altKey && ev.key === 'Escape') || ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'i')) {
      ev.preventDefault();
      requestCompletion('manual');
      return;
    }
    if (ev.key === 'F12') {
      ev.preventDefault();
      requestDefinition(offsetToPos(codeEl.value, codeEl.selectionStart));
      return;
    }
    if ((ev.metaKey || ev.ctrlKey) && ev.key === 'Enter') {
      ev.preventDefault();
      runAction(primaryExecMode());
      return;
    }
    if (ev.key === 'Tab') {
      ev.preventDefault();
      recordHistory(true);
      var start = codeEl.selectionStart;
      var end = codeEl.selectionEnd;
      var val = codeEl.value;
      if (ev.shiftKey) {
        var lineStart = val.lastIndexOf('\n', start - 1) + 1;
        var rm = 0;
        while (rm < 4 && lineStart + rm < val.length && val.charCodeAt(lineStart + rm) === 32) rm += 1;
        if (rm === 0 && lineStart < val.length && val.charCodeAt(lineStart) === 9) rm = 1;
        if (rm > 0) {
          codeEl.value = val.slice(0, lineStart) + val.slice(lineStart + rm);
          codeEl.selectionStart = Math.max(lineStart, start - rm);
          codeEl.selectionEnd = Math.max(lineStart, end - rm);
        }
      } else {
        codeEl.value = val.slice(0, start) + '    ' + val.slice(end);
        codeEl.selectionStart = codeEl.selectionEnd = start + 4;
      }
      recordHistory(true);
      onEditorChanged(false);
      renderCaretAndSelection(true);
      ensureCaretVisible();
      return;
    }
    if (ev.key === 'Enter' && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
      ev.preventDefault();
      recordHistory(true);
      var es = codeEl.selectionStart;
      var ee = codeEl.selectionEnd;
      var evVal = codeEl.value;
      var ls = evVal.lastIndexOf('\n', es - 1) + 1;
      var indent = '';
      var k2 = ls;
      while (k2 < es && (evVal.charCodeAt(k2) === 32 || evVal.charCodeAt(k2) === 9)) {
        indent += evVal.charAt(k2);
        k2 += 1;
      }
      var beforeTrim = evVal.slice(ls, es).replace(/[ \t]+$/, '');
      if (beforeTrim.length > 0 && beforeTrim.charAt(beforeTrim.length - 1) === '\x7b') {
        indent += '    ';
      }
      var insNl = '\n' + indent;
      codeEl.value = evVal.slice(0, es) + insNl + evVal.slice(ee);
      codeEl.selectionStart = codeEl.selectionEnd = es + insNl.length;
      recordHistory(true);
      hideSig();
      onEditorChanged(false);
      renderCaretAndSelection(true);
      ensureCaretVisible();
      return;
    }
    requestAnimationFrame(function () {
      renderCaretAndSelection(true);
      ensureCaretVisible();
    });
  });

  codeEl.addEventListener('keyup', function () {
    renderCaretAndSelection(false);
  });

  function retriggerCurrentView() {
    if (!ready || busy) return;
    if (activeTab === 'inspect') {
      runAction('inspect');
    } else if (activeTab === 'hotspot') {
      runAction('hotspot');
    } else if (activeTab === 'output') {
      runAction(lastOutputMode || 'run');
    }
  }

  exampleEl.addEventListener('change', function () {
    var k = exampleEl.value;
    if (EXAMPLES[k]) {
      recordHistory(true);
      codeEl.value = EXAMPLES[k];
      recordHistory(true);
      hideHover();
      hideComplete();
      hideSig();
      onEditorChanged(true);
      applyExampleSnapshot(k, true);
      retriggerCurrentView();
    }
  });

  btnRun.addEventListener('click', function () { runAction('run'); });
  if (btnTest) btnTest.addEventListener('click', function () { runAction('test'); });
  if (btnBench) btnBench.addEventListener('click', function () { runAction('bench'); });
  if (btnInspect) {
    btnInspect.addEventListener('click', function () {
      switchTab('inspect', true);
      runAction('inspect');
    });
  }
  btnCheck.addEventListener('click', function () { runAction('check'); });
  if (btnLint) btnLint.addEventListener('click', function () { runAction('lint'); });
  if (btnHotspot) btnHotspot.addEventListener('click', function () { runAction('hotspot'); });
  if (btnDownloadC) btnDownloadC.addEventListener('click', function () { runAction('emit-c'); });
  btnFmt.addEventListener('click', function () { runAction('fmt'); });

  if (targetEl) {
    applyDetectedTarget();
    targetEl.addEventListener('change', function () {
      userPickedTarget = true;
      if (activeTab === 'inspect' && ready && !busy) {
        runAction('inspect');
      }
    });
  }
  if (profileEl) {
    syncProfileControls();
    profileEl.addEventListener('change', function () {
      syncProfileControls();
      if (profileEl.value === 'custom' && flagsEl) {
        if (!flagsEl.value.trim()) flagsEl.value = '-O2';
        flagsEl.focus();
      }
      if (activeTab === 'inspect' && ready && !busy) {
        runAction('inspect');
      }
    });
  }
  if (flagsEl) {
    flagsEl.addEventListener('keydown', function (ev) {
      if (ev.key === 'Enter') {
        ev.preventDefault();
        if (activeTab === 'inspect' && ready && !busy) {
          runAction('inspect');
        }
      }
    });
  }

  function wireInspectPaneEvents(pane) {
    if (!pane) return;
    pane.addEventListener('mouseover', function (ev) {
      var row = ev.target && ev.target.closest ? ev.target.closest('.ins-line[data-src-line]') : null;
      var ln = row ? (parseInt(row.getAttribute('data-src-line'), 10) || 0) : 0;
      setGbHoverLine(ln);
    });
    pane.addEventListener('mouseleave', function () {
      setGbHoverLine(0);
    });
    pane.addEventListener('click', function (ev) {
      var row = ev.target && ev.target.closest ? ev.target.closest('.ins-line[data-src-line]') : null;
      if (!row) return;
      var ln = parseInt(row.getAttribute('data-src-line'), 10) || 0;
      if (ln > 0) {
        jumpToRange({ start: { line: ln - 1, character: 0 }, end: { line: ln - 1, character: 0 } });
      }
    });
  }
  wireInspectPaneEvents(inspectBodyEl);
  btnReset.addEventListener('click', function () {
    var k = exampleEl.value;
    recordHistory(true);
    codeEl.value = EXAMPLES[k] || EXAMPLES.hello;
    recordHistory(true);
    hideHover();
    hideComplete();
    hideSig();
    onEditorChanged(true);
    applyExampleSnapshot(k, true);
  });
  btnShare.addEventListener('click', function () {
    var url = window.location.href.split('#')[0] + '#code=' + encodeShare(codeEl.value);
    window.history.replaceState(null, '', url);
    SC_CODE.copyText(url).then(function (ok) {
      setStatus(ok ? 'Share link copied to clipboard' : 'Updated URL hash', 'status-ok');
    });
  });

  function tryLoadLocalBundle() {
    if (!localWasmBuf || !localStdJson || !workerPort) return;
    setStatus('Loading local bundle...', 'status-busy');
    postWorker({ type: 'load-local', wasmBytes: localWasmBuf, stdBundle: localStdJson }, [localWasmBuf]);
    localWasmBuf = null;
  }

  if (pickWasm) {
    pickWasm.addEventListener('change', function () {
      var f = pickWasm.files && pickWasm.files[0];
      if (!f) return;
      f.arrayBuffer().then(function (buf) {
        localWasmBuf = buf;
        setStatus(localStdJson ? 'Loading local bundle...' : 'Loaded super-c.wasm; now select std-bundle.json', 'status-busy');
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
        setStatus(localWasmBuf ? 'Loading local bundle...' : 'Loaded std-bundle.json; now select super-c.wasm', 'status-busy');
        tryLoadLocalBundle();
      });
    });
  }

  loadInitialCode();
  syncTestBenchButtons();
  setBusy(false);
  startWorker();

  return function unmountPlay() {
    mounted = false;
    if (lspSyncTimer) { clearTimeout(lspSyncTimer); lspSyncTimer = null; }
    if (hoverTimer) { clearTimeout(hoverTimer); hoverTimer = null; }
    if (hoverHideTimer) { clearTimeout(hoverHideTimer); hoverHideTimer = null; }
    if (compTimer) { clearTimeout(compTimer); compTimer = null; }
    if (caretTypingTimer) { clearTimeout(caretTypingTimer); caretTypingTimer = null; }
    for (var gi = 0; gi < globalCleanups.length; gi++) {
      var g = globalCleanups[gi];
      try { g[0].removeEventListener(g[1], g[2], g[3]); } catch (_) {}
    }
    globalCleanups = [];
    if (workerHandle && workerHandle.release) {
      try { workerHandle.release(); } catch (_) {}
    } else if (workerPort) {
      workerPort.onmessage = null;
    }
    workerHandle = null;
    workerPort = null;
    worker = null;
  };
  }

  window.__scUnmountPlay = function () {
    window.__scPlayMounted = false;
    if (activeUnmount) {
      var fn = activeUnmount;
      activeUnmount = null;
      fn();
    }
  };
  window.__scMountPlay = function () {
    window.__scUnmountPlay();
    activeUnmount = mountPlay();
    window.__scPlayMounted = !!activeUnmount;
  };
  if (document.querySelector('.play-shell')) {
    window.__scMountPlay();
  }
})();
)";
}
