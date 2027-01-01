// Static marketing and reference landing pages emitted for the Super-C website:
// `compare.html`, `install.html`, `benchmarks.html`, and `status.html`.

/// Main `<main>` content for `compare.html` (Super-C vs C, C++, Rust, Zig, Go, and Odin).
pub(package) const fn compare_main_html() str<'static> {
    return M"(<main class="content site-page site-page-wide" id="top">
<header class="site-hero">
  <div class="hero-overline"><span class="overline-rule" aria-hidden="true"></span><span>Language Comparison</span></div>
  <h1>Super-C vs C, C++, Rust, Zig, Go, and Odin</h1>
  <div class="cmp-filters" role="group" aria-label="Highlight a language column">
    <button type="button" class="kind-pill active" data-cmp-focus="all">All Languages</button>
    <button type="button" class="kind-pill" data-cmp-focus="c">Focus: C</button>
    <button type="button" class="kind-pill" data-cmp-focus="cpp">Focus: C++</button>
    <button type="button" class="kind-pill" data-cmp-focus="rust">Focus: Rust</button>
    <button type="button" class="kind-pill" data-cmp-focus="zig">Focus: Zig</button>
    <button type="button" class="kind-pill" data-cmp-focus="go">Focus: Go</button>
    <button type="button" class="kind-pill" data-cmp-focus="odin">Focus: Odin</button>
  </div>
</header>

<section class="site-section" aria-labelledby="cmp-matrix-h">
  <h2 id="cmp-matrix-h">Architectural Matrix</h2>
  <div class="cmp-table-wrap">
    <table class="cmp-table cmp-matrix" id="sc-cmp-table">
      <thead>
        <tr>
          <th scope="col">Capability</th>
          <th scope="col">Super-C</th>
          <th scope="col" data-cmp-col="c">C (C11 / C23)</th>
          <th scope="col" data-cmp-col="cpp">C++23</th>
          <th scope="col" data-cmp-col="rust">Rust</th>
          <th scope="col" data-cmp-col="zig">Zig</th>
          <th scope="col" data-cmp-col="go">Go</th>
          <th scope="col" data-cmp-col="odin">Odin</th>
        </tr>
      </thead>
      <tbody>
        <tr>
          <th scope="row">Memory safety</th>
          <td><span class="cmp-main">Borrow checker</span><span class="cmp-sub">Deterministic Free, leak check</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Manual</span><span class="cmp-sub">malloc/free; UB on misuse</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">RAII + smart ptrs</span><span class="cmp-sub">Dangling refs unchecked</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Borrow checker</span><span class="cmp-sub">Deterministic Drop</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Manual + defer</span><span class="cmp-sub">Debug/safe-mode checks</span></td>
          <td data-cmp-col="go"><span class="cmp-main">Tracing GC</span><span class="cmp-sub">Memory-safe; GC pauses</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">Manual + defer</span><span class="cmp-sub">context.allocator; no borrowck</span></td>
        </tr>
        <tr>
          <th scope="row">Static proofs</th>
          <td><span class="cmp-main">Built-in solver</span><span class="cmp-sub">requires, ensures, invariant</span></td>
          <td data-cmp-col="c"><span class="cmp-main">External tools</span><span class="cmp-sub">Frama-C, CBMC</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">External / C++26</span><span class="cmp-sub">Runtime contracts</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">External tools</span><span class="cmp-sub">Kani, Verus, Prusti</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Comptime asserts</span><span class="cmp-sub">No contract solver</span></td>
          <td data-cmp-col="go"><span class="cmp-main">None built in</span><span class="cmp-sub">Runtime bounds &amp; nil checks</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">#assert checks</span><span class="cmp-sub">No contract solver</span></td>
        </tr>
        <tr>
          <th scope="row">Constant-time crypto</th>
          <td><span class="cmp-main">Compiler-verified</span><span class="cmp-sub">Secret&lt;T&gt; + @constant_time</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Manual</span><span class="cmp-sub">Optimizer may add branches</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Manual</span><span class="cmp-sub">Optimizer may add branches</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Library barriers</span><span class="cmp-sub">subtle; not compiler-checked</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Manual</span><span class="cmp-sub">Stdlib conventions</span></td>
          <td data-cmp-col="go"><span class="cmp-main">Stdlib helpers</span><span class="cmp-sub">crypto/subtle; not checked</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">Manual</span><span class="cmp-sub">Stdlib conventions</span></td>
        </tr>
        <tr>
          <th scope="row">Backend &amp; deps</th>
          <td><span class="cmp-main">Self-hosted native</span><span class="cmp-sub">ARM64, x64, Wasm, C11; libc</span></td>
          <td data-cmp-col="c"><span class="cmp-main">GCC / Clang</span><span class="cmp-sub">LLVM or GNU backend</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">GCC / Clang / MSVC</span><span class="cmp-sub">External toolchain</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">LLVM</span><span class="cmp-sub">Optional Cranelift debug</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Native + LLVM</span><span class="cmp-sub">Self-hosted + LLVM release</span></td>
          <td data-cmp-col="go"><span class="cmp-main">Self-hosted native</span><span class="cmp-sub">Own linker; zero LLVM</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">LLVM</span><span class="cmp-sub">Fast package builds</span></td>
        </tr>
        <tr>
          <th scope="row">Concurrency</th>
          <td><span class="cmp-main">M:N launch</span><span class="cmp-sub">select, parallel for, Send/Sync</span></td>
          <td data-cmp-col="c"><span class="cmp-main">OS threads</span><span class="cmp-sub">pthreads / C11 threads</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Threads + coroutines</span><span class="cmp-sub">Stackless coroutines</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Threads + async</span><span class="cmp-sub">Colored async; external runtime</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">OS threads</span><span class="cmp-sub">Explicit I/O interfaces</span></td>
          <td data-cmp-col="go"><span class="cmp-main">M:N goroutines</span><span class="cmp-sub">Channels, select, race detector</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">OS threads</span><span class="cmp-sub">core:thread &amp; core:sync</span></td>
        </tr>
        <tr>
          <th scope="row">Custom allocators</th>
          <td><span class="cmp-main">Type-parameterized</span><span class="cmp-sub">Global, Arena, Stack</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Manual wrappers</span><span class="cmp-sub">Function pointers</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">std::pmr &amp; templates</span><span class="cmp-sub">Allocator-aware containers</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Global stable</span><span class="cmp-sub">Allocator trait on nightly</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Explicit param</span><span class="cmp-sub">std.mem.Allocator passed in</span></td>
          <td data-cmp-col="go"><span class="cmp-main">GC heap only</span><span class="cmp-sub">Runtime-managed</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">Implicit context</span><span class="cmp-sub">context.allocator + temp arena</span></td>
        </tr>
        <tr>
          <th scope="row">Portable SIMD</th>
          <td><span class="cmp-main">Simd&lt;T, N&gt;</span><span class="cmp-sub">Bit-exact math; AVX dispatch</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Intrinsics</span><span class="cmp-sub">Target-specific or auto-vec</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Intrinsics</span><span class="cmp-sub">Experimental std::simd</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Intrinsics stable</span><span class="cmp-sub">std::simd on nightly</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">@Vector(N, T)</span><span class="cmp-sub">Built-in language type</span></td>
          <td data-cmp-col="go"><span class="cmp-main">Assembly only</span><span class="cmp-sub">No portable SIMD type</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">#simd[N]T</span><span class="cmp-sub">core:simd &amp; array ops</span></td>
        </tr>
        <tr>
          <th scope="row">C interop</th>
          <td><span class="cmp-main">Direct headers</span><span class="cmp-sub">extern &ldquo;C&rdquo;, bindgen, --emit-c</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Native ABI</span><span class="cmp-sub">Zero boundary</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Direct headers</span><span class="cmp-sub">C subset compatibility</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">extern &ldquo;C&rdquo;</span><span class="cmp-sub">External bindgen crate</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">@cImport</span><span class="cmp-sub">Bundled Clang parser</span></td>
          <td data-cmp-col="go"><span class="cmp-main">cgo</span><span class="cmp-sub">Call overhead; harder cross-build</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">foreign blocks</span><span class="cmp-sub">Direct zero-overhead ABI</span></td>
        </tr>
        <tr>
          <th scope="row">Metaprogramming</th>
          <td><span class="cmp-main">const fn + reflect</span><span class="cmp-sub">Heap consts, inline for</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Preprocessor</span><span class="cmp-sub">Textual macros</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">constexpr + templates</span><span class="cmp-sub">consteval, concepts</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">const fn + macros</span><span class="cmp-sub">Declarative &amp; proc macros</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Unified comptime</span><span class="cmp-sub">Types &amp; values at compile time</span></td>
          <td data-cmp-col="go"><span class="cmp-main">go generate</span><span class="cmp-sub">External codegen + generics</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">Generics + when</span><span class="cmp-sub">Parametric poly &amp; RTTI</span></td>
        </tr>
        <tr>
          <th scope="row">Toolchain</th>
          <td><span class="cmp-main">Single binary</span><span class="cmp-sub">Build, test, fmt, lint, doc, LSP</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Separate tools</span><span class="cmp-sub">Compiler, build, lint, format</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Separate tools</span><span class="cmp-sub">CMake, clang-tidy, clang-format</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Cargo suite</span><span class="cmp-sub">rustc, clippy, rust-analyzer</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Single binary</span><span class="cmp-sub">Build, test, fmt, C cross-cc</span></td>
          <td data-cmp-col="go"><span class="cmp-main">go + gopls</span><span class="cmp-sub">One CLI + separate LSP</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">odin + ols</span><span class="cmp-sub">Single compiler + separate LSP</span></td>
        </tr>
        <tr>
          <th scope="row">Determinism</th>
          <td><span class="cmp-main">2&times; fixpoint</span><span class="cmp-sub">Byte-identical gate per change</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Flag-dependent</span><span class="cmp-sub">Varies by compiler</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Flag-dependent</span><span class="cmp-sub">Varies by compiler</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Reproducible flags</span><span class="cmp-sub">Supported with remap flags</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Deterministic</span><span class="cmp-sub">Self-hosted builds</span></td>
          <td data-cmp-col="go"><span class="cmp-main">Reproducible</span><span class="cmp-sub">Built in with -trimpath</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">LLVM-dependent</span><span class="cmp-sub">Varies with backend flags</span></td>
        </tr>
        <tr>
          <th scope="row">Ecosystem</th>
          <td><span class="cmp-main">Early stage</span><span class="cmp-sub">Young ecosystem; active dev</span></td>
          <td data-cmp-col="c"><span class="cmp-main">Universal</span><span class="cmp-sub">Decades of libs &amp; kernels</span></td>
          <td data-cmp-col="cpp"><span class="cmp-main">Massive</span><span class="cmp-sub">Production across industries</span></td>
          <td data-cmp-col="rust"><span class="cmp-main">Mature</span><span class="cmp-sub">Large crates.io ecosystem</span></td>
          <td data-cmp-col="zig"><span class="cmp-main">Growing</span><span class="cmp-sub">Pre-1.0 community</span></td>
          <td data-cmp-col="go"><span class="cmp-main">Massive</span><span class="cmp-sub">Cloud &amp; networking standard</span></td>
          <td data-cmp-col="odin"><span class="cmp-main">Established</span><span class="cmp-sub">Games, graphics, native tools</span></td>
        </tr>
      </tbody>
    </table>
  </div>
</section>

<section class="site-section" aria-labelledby="cmp-tradeoffs-h">
  <h2 id="cmp-tradeoffs-h">Key Design Tradeoffs</h2>
  <div class="site-card-grid">
    <article class="site-card">
      <div class="site-card-kicker">01 &middot; vs C &amp; C++</div>
      <h3>C control without undefined-behavior roulette</h3>
      <p>Super-C keeps C&rsquo;s direct memory layout, explicit control flow, and zero hidden runtime overhead while eliminating null dereferences, use-after-free, buffer overreads, and data races at compile time. When you need C compatibility, <code>extern "C"</code> verifies header layouts directly and <code>--emit-c</code> outputs readable C11.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">02 &middot; vs Rust</div>
      <h3>Static proofs, uncolored concurrency, and zero LLVM</h3>
      <p>Super-C adopts ownership and exclusive <code>&amp;mut</code> borrowing, then adds built-in <code>requires</code>/<code>ensures</code> proofs, <code>@constant_time</code> verification, stackful M:N <code>launch</code> coroutines without <code>async</code> function coloring, and allocator-parameterized collections inside a single dependency-free binary.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">03 &middot; vs Zig</div>
      <h3>Compile-time safety guarantees over runtime checks</h3>
      <p>Both languages value explicit allocators, zero-bloat toolchains, and strong C interop. Zig relies on manual lifetime discipline plus debug/safe-mode runtime checks; Super-C enforces borrow safety, deterministic <code>Free</code> drops, and formal contract proofs statically before code executes.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">04 &middot; vs Go</div>
      <h3>Goroutine ergonomics without a garbage collector</h3>
      <p>Super-C shares Go&rsquo;s fast self-hosted zero-LLVM builds and uncolored stackful M:N concurrency (<code>launch</code>, channels, <code>select</code>), while eliminating GC pauses, runtime heap overhead, and <code>cgo</code> call penalties through static ownership, compile-time <code>Send</code>/<code>Sync</code> race checking, and direct <code>extern "C"</code>.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">05 &middot; vs Odin</div>
      <h3>Data-oriented control with static verification</h3>
      <p>Both value C-family readability, custom allocators, built-in SIMD, and zero-overhead C FFI. Odin prioritizes manual memory freedom via <code>context.allocator</code> and LLVM codegen; Super-C adds compile-time borrow checking, deterministic <code>Free</code> destructors, static contract proofs, and a self-hosted native backend.</p>
    </article>
    <article class="site-card site-card-honest">
      <div class="site-card-kicker">06 &middot; Honest Tradeoffs</div>
      <h3>When to choose another language today</h3>
      <p>Choose <strong>Go</strong> for cloud services needing a huge network ecosystem and effortless GC. Choose <strong>Rust</strong> for crates.io maturity and long-term edition stability. Choose <strong>Odin</strong> for games and graphics with rich bundled <code>vendor:</code> bindings and no borrow checker. Choose <strong>C/C++</strong> or <strong>Zig</strong> for deep legacy C++ or drop-in C cross-compilation.</p>
    </article>
  </div>
  <div class="site-cta-row">
    <a class="band-link" href="guides/book-appendices-appendix-c-migration.html">Appendix C: Syntax Cheat Sheet for C, C++, and Rust &rarr;</a>
    <a class="band-link" href="benchmarks.html">See Measured Compiler &amp; Native Codegen Benchmarks &rarr;</a>
  </div>
</section>
</main>
)";
}

/// Main `<main>` content for `install.html` (downloads, quickstart, LSP, and building from source).
pub(package) const fn install_main_html() str<'static> {
    return M"(<main class="content site-page" id="top">
<header class="site-hero">
  <div class="hero-overline"><span class="overline-rule" aria-hidden="true"></span><span>Downloads &amp; Toolchain</span></div>
  <h1>Install Super-C</h1>
  <p class="site-lead">One self-hosted binary containing the native compiler, linker, proof solver, formatter, linter, test runner, profiler, doc generator, and Language Server. Zero LLVM, zero external runtime, libc only.</p>
</header>

<section class="site-section" aria-labelledby="inst-quick-h">
  <div class="site-section-head">
    <div class="inst-quick-title">
      <h2 id="inst-quick-h">macOS &amp; Linux (Recommended)</h2>
      <span id="inst-detected-pill" class="status-pill ok" hidden></span>
    </div>
    <a id="inst-direct-link" class="band-link" href="https://github.com/AntoineBastide47/super-c/releases" target="_blank" rel="noopener" hidden></a>
  </div>
  <p id="inst-quick-note" class="site-note">Installs the latest release binary plus <code>std/</code>, <code>ffi/</code>, and prebuilt std proof caches into <code>~/.super-c</code>, updates <code>PATH</code>, and runs your first project.</p>
  <div class="inst-cmd-card">
    <div class="inst-cmd-head">
      <span id="inst-cmd-label" class="inst-cmd-label">macOS (Apple Silicon) &middot; Linux (x86-64 / ARM64)</span>
      <button id="inst-cmd-copy" type="button" class="code-tool-btn inst-copy-btn" data-copy-text="curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh&#10;export PATH=&quot;$HOME/.super-c/bin:$PATH&quot;&#10;super-c new hello &amp;&amp; cd hello &amp;&amp; super-c run">Copy</button>
    </div>
    <pre class="inst-cmd-pre"><code id="inst-cmd-code">curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh
export PATH="$HOME/.super-c/bin:$PATH"
super-c new hello &amp;&amp; cd hello &amp;&amp; super-c run</code></pre>
  </div>
  <div class="inst-sub-cmds">
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">Verify installation</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="super-c --help">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>super-c --help</code></pre>
    </div>
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">Upgrade in place later</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="super-c update">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>super-c update</code></pre>
    </div>
  </div>
</section>

<section class="site-section" aria-labelledby="inst-archives-h">
  <div class="site-section-head">
    <h2 id="inst-archives-h">Direct Release Archives</h2>
    <a class="band-link" href="https://github.com/AntoineBastide47/super-c/releases" target="_blank" rel="noopener">All GitHub Releases &#8599;</a>
  </div>
  <div class="cmp-table-wrap">
    <table class="cmp-table">
      <thead>
        <tr>
          <th scope="col">Platform</th>
          <th scope="col">Architecture</th>
          <th scope="col">Format / Linker</th>
          <th scope="col">Release Archive</th>
        </tr>
      </thead>
      <tbody>
        <tr data-target-id="macos-arm64">
          <th scope="row">macOS</th>
          <td>Apple Silicon (<code>arm64</code>)</td>
          <td>Native Mach-O</td>
          <td><a href="https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-macos-arm64.tar.gz"><code>super-c-macos-arm64.tar.gz</code></a></td>
        </tr>
        <tr data-target-id="linux-x86_64">
          <th scope="row">Linux</th>
          <td><code>x86_64</code></td>
          <td>Native ELF</td>
          <td><a href="https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-linux-x86_64.tar.gz"><code>super-c-linux-x86_64.tar.gz</code></a></td>
        </tr>
        <tr data-target-id="linux-aarch64">
          <th scope="row">Linux</th>
          <td><code>aarch64</code></td>
          <td>Native ELF</td>
          <td><a href="https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-linux-aarch64.tar.gz"><code>super-c-linux-aarch64.tar.gz</code></a></td>
        </tr>
        <tr data-target-id="windows-x86_64">
          <th scope="row">Windows</th>
          <td><code>x86_64</code></td>
          <td>Native PE/COFF</td>
          <td><a href="https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-windows-x86_64.zip"><code>super-c-windows-x86_64.zip</code></a></td>
        </tr>
        <tr data-target-id="wasm32-wasip1">
          <th scope="row">WebAssembly</th>
          <td><code>wasm32-wasip1</code></td>
          <td>Native Wasm module</td>
          <td><a href="https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-wasm32-wasip1.tar.gz"><code>super-c-wasm32-wasip1.tar.gz</code></a></td>
        </tr>
      </tbody>
    </table>
  </div>
  <p class="site-note">Keep the bundled <code>std/</code> and <code>ffi/</code> directories beside the <code>super-c</code> binary (or up to two parent directories above), or set <code>SC_STD_DIR</code>. For <code>extern "C"</code> headers and libc linking, Super-C uses the system C SDK (Xcode CLT on macOS, system libc on Linux, mingw-w64 on Windows, wasi-sdk on WASI; override with <code>--sysroot=DIR</code>).</p>
</section>

<section class="site-section" aria-labelledby="inst-start-h">
  <h2 id="inst-start-h">First Project &amp; Editor Setup</h2>
  <div class="site-card-grid">
    <article class="site-card">
      <div class="site-card-kicker">01 &middot; Create &amp; Run</div>
      <h3>Scaffold a project in one command</h3>
      <div class="inst-cmd-card inst-cmd-compact">
        <div class="inst-cmd-head">
          <span class="inst-cmd-label">New project</span>
          <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="super-c new hello && cd hello && super-c run">Copy</button>
        </div>
        <pre class="inst-cmd-pre"><code>super-c new hello &amp;&amp; cd hello &amp;&amp; super-c run</code></pre>
      </div>
      <p>Run <code>super-c release</code> for an optimized, stripped native binary, <code>super-c test</code> for leak-checked unit tests, or <code>super-c inspect</code> to view LIR and machine code.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">02 &middot; Editor LSP</div>
      <h3>Built-in Language Server</h3>
      <div class="inst-cmd-card inst-cmd-compact">
        <div class="inst-cmd-head">
          <span class="inst-cmd-label">Stdio LSP</span>
          <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="super-c lsp">Copy</button>
        </div>
        <pre class="inst-cmd-pre"><code>super-c lsp</code></pre>
      </div>
      <p>The compiler includes a full LSP server for semantic tokens, live diagnostics, completions, type hovers, inlay hints, and go-to-definition. A matching VS Code extension lives in <code>editors/vscode/</code>.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">03 &middot; WebAssembly WASI</div>
      <h3>Run the compiler inside Wasmtime</h3>
      <div class="inst-cmd-card inst-cmd-compact">
        <div class="inst-cmd-head">
          <span class="inst-cmd-label">WASI invocation</span>
          <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="wasmtime run --dir=. --dir=&quot;$D&quot; --argv0 &quot;$D/super-c.wasm&quot; &quot;$D/super-c.wasm&quot; lint app.spc">Copy</button>
        </div>
        <pre class="inst-cmd-pre"><code>wasmtime run --dir=. --dir="$D" --argv0 "$D/super-c.wasm" "$D/super-c.wasm" lint app.spc</code></pre>
      </div>
      <p>Pass the unpacked archive directory <code>$D</code> and <code>--argv0 "$D/super-c.wasm"</code> so the WASI module resolves <code>std/</code> beside itself. Or try it directly in the <a href="play.html">browser Playground</a>.</p>
    </article>
    <article class="site-card">
      <div class="site-card-kicker">04 &middot; Build From Source</div>
      <h3>Self-host from the Git repository</h3>
      <div class="inst-cmd-card inst-cmd-compact">
        <div class="inst-cmd-head">
          <span class="inst-cmd-label">Clone &amp; self-host</span>
          <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="git clone https://github.com/AntoineBastide47/super-c.git && cd super-c && super-c release">Copy</button>
        </div>
        <pre class="inst-cmd-pre"><code>git clone https://github.com/AntoineBastide47/super-c.git &amp;&amp; cd super-c &amp;&amp; super-c release</code></pre>
      </div>
      <p>The entire compiler is written in Super-C and rebuilds itself to a byte-identical two-generation fixpoint with no CMake, Cargo, or LLVM checkout.</p>
    </article>
  </div>
  <div class="site-cta-row">
    <a class="band-link" href="guides/book-01-getting-started-01-installation.html">Read Ch. 1.1: Installation &amp; Toolchain &rarr;</a>
    <a class="band-link" href="status.html">View All 11 Targets &amp; Sysroot Notes &rarr;</a>
  </div>
</section>
</main>
)";
}

/// Main `<main>` content for `benchmarks.html` (verified Apple M3 Max compiler & native_suite measurements).
pub(package) const fn benchmarks_main_html() str<'static> {
    return M"(<main class="content site-page" id="top">
<header class="site-hero">
  <div class="hero-overline"><span class="overline-rule" aria-hidden="true"></span><span>Measured Performance</span></div>
  <h1>Benchmarks</h1>
  <p class="site-lead">Reproducible native ARM64 codegen, compile-time, binary-size, and standard library benchmarks measured directly on this repository using the release compiler binary (<code>super-c release</code>).</p>
  <div class="bench-env-strip">
    <span><strong>Host:</strong> Apple M3 Max (Darwin arm64)</span>
    <span><strong>Compiler:</strong> Release binary (<code>build/release/super-c</code>)</span>
    <span><strong>Baseline:</strong> <code>super-c release --emit-c</code> + Clang 23.1.7 <code>-O3 -flto=full</code></span>
    <span><strong>Protocol:</strong> 15 interleaved timed rounds, warmup discarded, 3-field digest verified</span>
  </div>
</header>

<section class="home-pillars bench-pillars" aria-label="Headline benchmark numbers">
  <div class="pillar">
    <div class="pillar-metric"><strong>0.82&times;</strong><em>geomean</em></div>
    <div class="pillar-title">Native vs Clang 23 -O3 -flto=full</div>
    <p>Across 13 verified compute kernels, Super-C&rsquo;s zero-LLVM <code>a64gen</code> backend wins 12 / 13 and runs ~22% faster overall.</p>
  </div>
  <div class="pillar">
    <div class="pillar-metric"><strong>0.43</strong><em>sec</em></div>
    <div class="pillar-title">1-File Incremental Edit</div>
    <p>Real code edit across 264 compiler files (727k LOC) + 174 std files (261k LOC) rebuilds in 425 ms via <code>.ws_image</code>, byte-identical to cold builds.</p>
  </div>
  <div class="pillar">
    <div class="pillar-metric"><strong>50.6</strong><em>KiB</em></div>
    <div class="pillar-title">Stripped Hello Binary</div>
    <p>Minimal native ARM64 release executable compiled and linked in 137 ms with zero external runtime.</p>
  </div>
  <div class="pillar">
    <div class="pillar-metric"><strong>5.54</strong><em>GB/s</em></div>
    <div class="pillar-title">std::json vs SIMD Parsers</div>
    <p>Single-threaded <code>std::json</code> On-Demand runs 2.76&times; faster than <code>simdjson 4.6.4</code> (8.1 vs 11.9 MB RSS); mutable Arena DOM runs 3.43&times; faster than <code>yyjson</code> (8.9 vs 28.9 MB RSS) and serialization hits 6.65 GB/s.</p>
  </div>
</section>

<section class="site-section" aria-labelledby="bench-native-h">
  <h2 id="bench-native-h">Native Codegen: <code>a64gen</code> vs Clang 23.1.7 <code>-O3 -flto=full</code></h2>
  <p class="site-note">All 13 kernels from <code>bench/native_suite/</code> compile the exact same Super-C source through two paths: Super-C&rsquo;s zero-LLVM ARM64 backend (<code>super-c release</code>) vs C11 emitted by <code>super-c release --emit-c</code> compiled with Clang 23.1.7 <code>-O3 -flto=full</code> using identical semantic flags (<code>-funsigned-char</code>, <code>-ffp-contract=off</code>, <code>-fno-builtin-&lt;libm&gt;</code>, <code>apple-m1</code> ISA baseline) so Clang gets full cross-TU LTO to match Super-C&rsquo;s whole-program LIR optimizer and IPRA. Ratios below <code>1.00&times;</code> mean Super-C native is faster (bar width is scaled to <code>1.00&times;</code> Clang baseline).</p>
  <div class="cmp-table-wrap">
    <table class="cmp-table bench-table">
      <thead>
        <tr>
          <th scope="col">Kernel</th>
          <th scope="col">Input</th>
          <th scope="col">Native <code>a64gen</code></th>
          <th scope="col"><code>--emit-c</code> Clang <code>-O3 -flto=full</code></th>
          <th scope="col">Ratio (Native / Clang)</th>
        </tr>
      </thead>
      <tbody>
        <tr><th scope="row"><code>matmul</code></th><td>64&times;64</td><td>36,166 ns</td><td>78,292 ns</td><td><span class="bench-ratio win">0.46&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:46%"></span></span></td></tr>
        <tr><th scope="row"><code>expr_trees</code></th><td>depth = 10</td><td>48,000 ns</td><td>64,959 ns</td><td><span class="bench-ratio win">0.74&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:74%"></span></span></td></tr>
        <tr><th scope="row"><code>walsh_hadamard</code></th><td>n = 4,096</td><td>23,374 ns</td><td>29,875 ns</td><td><span class="bench-ratio win">0.78&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:78%"></span></span></td></tr>
        <tr><th scope="row"><code>life</code></th><td>32&times;32</td><td>41,541 ns</td><td>52,458 ns</td><td><span class="bench-ratio win">0.79&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:79%"></span></span></td></tr>
        <tr><th scope="row"><code>pipeline</code></th><td>n = 16,384</td><td>3,832 ns</td><td>4,666 ns</td><td><span class="bench-ratio win">0.82&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:82%"></span></span></td></tr>
        <tr><th scope="row"><code>histogram</code></th><td>n = 16,384</td><td>8,584 ns</td><td>10,333 ns</td><td><span class="bench-ratio win">0.83&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:83%"></span></span></td></tr>
        <tr><th scope="row"><code>chacha20</code></th><td>4 KiB</td><td>14,458 ns</td><td>17,125 ns</td><td><span class="bench-ratio win">0.84&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:84%"></span></span></td></tr>
        <tr><th scope="row"><code>nqueens</code></th><td>n = 8</td><td>11,166 ns</td><td>12,666 ns</td><td><span class="bench-ratio win">0.88&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:88%"></span></span></td></tr>
        <tr><th scope="row"><code>lower_bound</code></th><td>n = 4,096</td><td>23,250 ns</td><td>26,125 ns</td><td><span class="bench-ratio win">0.89&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:89%"></span></span></td></tr>
        <tr><th scope="row"><code>divisor_sum</code></th><td>n = 100,000,000</td><td>18,292 ns</td><td>20,500 ns</td><td><span class="bench-ratio win">0.89&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:89%"></span></span></td></tr>
        <tr><th scope="row"><code>compaction</code></th><td>n = 16,384</td><td>21,083 ns</td><td>23,501 ns</td><td><span class="bench-ratio win">0.90&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:90%"></span></span></td></tr>
        <tr><th scope="row"><code>crc32c</code></th><td>16 KiB</td><td>20,583 ns</td><td>20,708 ns</td><td><span class="bench-ratio win">0.99&times;</span><span class="bench-bar"><span class="bench-bar-fill win" style="width:99%"></span></span></td></tr>
        <tr><th scope="row"><code>max_subarray</code></th><td>n = 2,000</td><td>3,126 ns</td><td>3,083 ns</td><td><span class="bench-ratio tie">1.01&times;</span><span class="bench-bar"><span class="bench-bar-fill tie" style="width:100%"></span></span></td></tr>
      </tbody>
      <tfoot>
        <tr>
          <th scope="row">Geometric Mean (13 kernels)</th>
          <td>All digests verified</td>
          <td colspan="2">Super-C native wins 12 / 13 kernels</td>
          <td><span class="bench-ratio win"><strong>0.82&times;</strong></span></td>
        </tr>
      </tfoot>
    </table>
  </div>
</section>

<section class="site-section" aria-labelledby="bench-compile-h">
  <h2 id="bench-compile-h">Compiler Speed &amp; Binary Footprint</h2>
  <div class="cmp-table-wrap">
    <table class="cmp-table bench-table">
      <thead>
        <tr>
          <th scope="col">Workload</th>
          <th scope="col">Scope</th>
          <th scope="col">Caches</th>
          <th scope="col">Wall Time</th>
          <th scope="col">Output Size</th>
        </tr>
      </thead>
      <tbody>
        <tr>
          <th scope="row"><code>super-c build</code> (self-host debug)</th>
          <td>264 compiler files (727k LOC) + 174 std files (261k LOC)</td>
          <td>Disabled (<code>SC_NO_CACHE=1</code>)</td>
          <td><strong>5.14 s</strong></td>
          <td>32.5 MiB</td>
        </tr>
        <tr>
          <th scope="row"><code>super-c release</code> (self-host <code>-O3</code>)</th>
          <td>Full LIR optimizer + greedy RA + Mach-O link</td>
          <td>Disabled (<code>SC_NO_CACHE=1</code>)</td>
          <td><strong>12.06 s</strong></td>
          <td>22.2 MiB</td>
        </tr>
        <tr>
          <th scope="row"><code>super-c build</code> (incremental code edit)</th>
          <td>Full compiler workspace (1-file code edit, 2/590 objects rebuilt)</td>
          <td>Warm <code>.ws_image</code> + <code>.tu_cache</code> + <code>.prove</code></td>
          <td><strong>0.43 s</strong></td>
          <td>32.4 MiB</td>
        </tr>
        <tr>
          <th scope="row"><code>super-c build</code> (comment-only edit)</th>
          <td>Full compiler workspace (position-preserving comment edit)</td>
          <td>Token-hashed <code>.emit_stamp</code></td>
          <td><strong>19 ms</strong></td>
          <td>32.4 MiB</td>
        </tr>
        <tr>
          <th scope="row"><code>super-c build hello.spc</code></th>
          <td>Single-file <code>println("hello")</code></td>
          <td>Default</td>
          <td><strong>130 ms</strong></td>
          <td>156.4 KiB</td>
        </tr>
        <tr>
          <th scope="row"><code>super-c release hello.spc</code></th>
          <td>Single-file <code>println("hello")</code>, stripped</td>
          <td>Default</td>
          <td><strong>137 ms</strong></td>
          <td>50.6 KiB</td>
        </tr>
      </tbody>
    </table>
  </div>
</section>

<section class="site-section" aria-labelledby="bench-json-h">
  <h2 id="bench-json-h">Library Benchmark: <code>std::json</code> vs SIMD Parsers (C++, C, Rust, Go &amp; Python)</h2>
  <p class="site-note">Apple M3 Max (14 cores, 25 warm rounds, 84/84 lanes pass exact 64-bit checksum and RFC 8259 / UTF-8 validation; <code>metrics</code> 3.16 MB / 40k objects, <code>ndjson</code> 6.33 MB / 80k lines). All baselines are SIMD with full LTO and native CPU tuning: C++ <code>simdjson 4.6.4</code> &amp; <code>Glaze 9.1.0</code> (Clang 23.1.7 <code>-O3 -flto=full -mcpu=native -std=c++23</code>), C <code>yyjson 0.13.0</code>, Rust <code>sonic-rs 0.5.13</code> (<code>rustc 1.98.1 -C target-cpu=native</code>, fat LTO), Go <code>bytedance/sonic 1.16.0</code> (<code>go 1.27.1</code>), and Python <code>orjson 3.13.0</code>. Peak RSS is kernel-measured (<code>wait4</code>) in isolated single-dataset runs.</p>
  <div class="cmp-table-wrap">
    <table class="cmp-table bench-table">
      <thead>
        <tr>
          <th scope="col">Layer</th>
          <th scope="col">Super-C (MB/s)</th>
          <th scope="col"><code>simdjson</code> / <code>Glaze</code></th>
          <th scope="col"><code>yyjson</code> / <code>sonic-rs</code></th>
          <th scope="col">Go <code>sonic</code> / <code>orjson</code></th>
          <th scope="col">Peak RSS (MB)</th>
          <th scope="col">vs Fastest Baseline</th>
        </tr>
      </thead>
      <tbody>
        <tr><th scope="row">On-Demand (1T, metrics)</th><td><strong>5,545</strong></td><td>2,008 / 578</td><td>- / 197</td><td>68 / -</td><td><strong>8.1</strong> vs 11.9</td><td><span class="bench-ratio win">2.76&times;</span> vs <code>simdjson</code></td></tr>
        <tr><th scope="row">Typed / SoA (1T)</th><td><strong>5,505 / 5,390</strong></td><td>1,938 / 1,768</td><td>1,249 / 823</td><td>484 / -</td><td><strong>8.1</strong> vs 13.8</td><td><span class="bench-ratio win">2.84&times;</span> vs <code>simdjson</code></td></tr>
        <tr><th scope="row">Tape DOM (1T, read-only)</th><td><strong>2,311</strong></td><td>961 / -</td><td>1,275 / -</td><td>- / -</td><td><strong>14.1</strong> vs 15.9</td><td><span class="bench-ratio win">1.81&times;</span> vs <code>yyjson</code></td></tr>
        <tr><th scope="row">Arena DOM (1T, mutable)</th><td><strong>2,606</strong></td><td>- / 292</td><td>760 / 495</td><td>283 / 158</td><td><strong>8.9</strong> vs 28.9</td><td><span class="bench-ratio win">3.43&times;</span> vs <code>yyjson</code></td></tr>
        <tr><th scope="row">Serialize (1T)</th><td><strong>6,651</strong></td><td>1,196 / 1,946</td><td>1,436 / 913</td><td>407 / 912</td><td><strong>9.7</strong> vs 13.0</td><td><span class="bench-ratio win">3.42&times;</span> vs <code>Glaze</code></td></tr>
        <tr><th scope="row">Parallel NDJSON (MT)</th><td><strong>15,385</strong></td><td>7,182 / 6,069</td><td>2,371 / 4,605</td><td>1,537 / 116 (1T)</td><td><strong>14.4</strong> vs 29.2</td><td><span class="bench-ratio win">2.14&times;</span> vs <code>simdjson</code></td></tr>
        <tr><th scope="row">Parallel Array (MT)</th><td><strong>11,809</strong></td><td>- / -</td><td>- / -</td><td>- / -</td><td><strong>8.1</strong> (8.4 reduce)</td><td>22,808 reduce</td></tr>
      </tbody>
      <tfoot>
        <tr>
          <th scope="row"><code>nested</code> UTF-8 (580 KB)</th>
          <td colspan="5">On-Demand <strong>3,730</strong> (1.97&times; <code>simdjson</code>) &middot; Typed <strong>1,637</strong> (1.97&times; <code>Glaze</code>) &middot; Tape <strong>1,724</strong> (1.21&times; <code>yyjson</code>) &middot; Arena <strong>1,416</strong> (1.90&times;)</td>
          <td><span class="bench-ratio win"><strong>84/84 OK</strong></span></td>
        </tr>
        <tr>
          <th scope="row">Real-world DOM (1T)</th>
          <td colspan="5"><code>geo_floats</code> <strong>2,181</strong> (1.34&times;) &middot; <code>social_utf8</code> <strong>2,550</strong> (2.10&times;) &middot; <code>catalog_pretty</code> <strong>2,782</strong> (1.23&times;) vs <code>yyjson</code></td>
          <td><span class="bench-ratio win"><strong>6 / 6 wins</strong></span></td>
        </tr>
      </tfoot>
    </table>
  </div>
</section>

<section class="site-section" aria-labelledby="bench-compress-h">
  <h2 id="bench-compress-h">Library Benchmark: <code>std::compress</code> vs C Libraries (LZ4, DEFLATE, gzip, zlib &amp; Zstd)</h2>
  <p class="site-note">Apple M3 Max (14 cores, 15 timed rounds, 85/85 lanes pass exact FNV-64 round-trip verification on an 8.08 MiB mixed <code>.spc</code>, JSON, and binary corpus). Compares pure Super-C <code>std::compress</code> against C baselines compiled with Clang 23.1.7 <code>-O3 -flto=full -mcpu=native</code>: <code>liblz4 1.11.1</code> (content checksum enabled), <code>libzstd 1.6.0</code> (14 workers, 512 KiB jobs for MT), <code>libdeflate 1.27</code>, <code>zlib-ng 2.3.3</code>, and system <code>zlib</code> with reused contexts. Peak RSS is kernel-measured (<code>wait4</code>) in isolated single-lane runs.</p>
  <div class="cmp-table-wrap">
    <table class="cmp-table bench-table">
      <thead>
        <tr>
          <th scope="col">Format / Level</th>
          <th scope="col">Super-C Comp / Decomp</th>
          <th scope="col">Ratio</th>
          <th scope="col">Fastest C (MB/s)</th>
          <th scope="col">Peak RSS (MB)</th>
          <th scope="col">vs Fastest C</th>
        </tr>
      </thead>
      <tbody>
        <tr><th scope="row">LZ4 Block (fast, 1T)</th><td><strong>1,242 / 7,009</strong></td><td>2.61&times;</td><td><code>liblz4</code> 976 / 5,182</td><td>13.3 vs 13.1</td><td><span class="bench-ratio-inline win">1.27&times;</span> / <span class="bench-ratio-inline win">1.35&times;</span></td></tr>
        <tr><th scope="row">LZ4 Frame (1T)</th><td><strong>1,078 / 4,137</strong></td><td>2.60&times;</td><td><code>liblz4</code> 806 / 2,490</td><td>13.3 vs 13.2</td><td><span class="bench-ratio-inline win">1.34&times;</span> / <span class="bench-ratio-inline win">1.66&times;</span></td></tr>
        <tr><th scope="row">DEFLATE L6 (1T)</th><td><strong>185 / 1,711</strong></td><td>3.83&times;</td><td><code>libdeflate</code> 164 / 1,524</td><td>12.8 vs 12.8</td><td><span class="bench-ratio-inline win">1.13&times;</span> / <span class="bench-ratio-inline win">1.12&times;</span></td></tr>
        <tr><th scope="row">gzip L6 (1T)</th><td><strong>181 / 1,601</strong></td><td>3.83&times;</td><td><code>libdeflate</code> 164 / 1,491</td><td>12.8 vs 12.8</td><td><span class="bench-ratio-inline win">1.10&times;</span> / <span class="bench-ratio-inline win">1.07&times;</span></td></tr>
        <tr><th scope="row">zlib L6 (1T)</th><td><strong>185 / 1,629</strong></td><td>3.83&times;</td><td><code>libdeflate</code> 164 / 1,536</td><td>12.8 vs 12.8</td><td><span class="bench-ratio-inline win">1.13&times;</span> / <span class="bench-ratio-inline win">1.06&times;</span></td></tr>
        <tr><th scope="row">Zstd L1 (1T)</th><td><strong>886 / 2,003</strong></td><td>3.46&times;</td><td><code>libzstd</code> 806 / 1,898</td><td>14.0 vs 12.8</td><td><span class="bench-ratio-inline win">1.10&times;</span> / <span class="bench-ratio-inline win">1.05&times;</span></td></tr>
        <tr><th scope="row">Zstd L3 (default, 1T)</th><td><strong>571 / 1,988</strong></td><td>3.80&times;</td><td><code>libzstd</code> 513 / 1,702</td><td>13.6 vs 13.3</td><td><span class="bench-ratio-inline win">1.11&times;</span> / <span class="bench-ratio-inline win">1.17&times;</span></td></tr>
        <tr><th scope="row">Zstd L6 (1T)</th><td><strong>230 / 2,044</strong></td><td>4.22&times;</td><td><code>libzstd</code> 178 / 1,986</td><td>16.0 vs 14.9</td><td><span class="bench-ratio-inline win">1.29&times;</span> / <span class="bench-ratio-inline win">1.03&times;</span></td></tr>
        <tr><th scope="row">Zstd Parallel L1 (MT)</th><td><strong>5,636</strong> / -</td><td>3.31&times;</td><td><code>libzstd</code> 3,052 / -</td><td><strong>17.1</strong> vs 24.4</td><td><span class="bench-ratio-inline win">1.85&times;</span> comp</td></tr>
        <tr><th scope="row">Zstd Parallel L3 (MT)</th><td><strong>3,757</strong> / -</td><td>3.45&times;</td><td><code>libzstd</code> 2,415 / -</td><td><strong>23.7</strong> vs 28.2</td><td><span class="bench-ratio-inline win">1.56&times;</span> comp</td></tr>
      </tbody>
      <tfoot>
        <tr>
          <th scope="row">Extra levels (1T)</th>
          <td colspan="4">LZ4 HC-9 <strong>93.1 / 7,261</strong> (1.42&times; / 1.36&times;) &middot; DEFLATE L1 <strong>617</strong> (1.58&times; <code>zlib-ng</code>) &middot; L9 <strong>93.5</strong> (1.22&times;) &middot; L12 <strong>14.9</strong> (1.26&times; <code>libdeflate</code>) &middot; Zstd L9 <strong>150 / 2,135</strong> (1.16&times; / 1.03&times;) &middot; L19 <strong>3.9 / 1,753</strong> (1.06&times; / 1.18&times;)</td>
          <td><span class="bench-ratio win"><strong>85/85 OK</strong></span></td>
        </tr>
        <tr>
          <th scope="row">Parallel &amp; checksums</th>
          <td colspan="4">LZ4 par-256K <strong>6,830</strong> MB/s &middot; gzip par L1 <strong>4,616</strong> / L6 <strong>1,559</strong> MB/s &middot; CRC32 <strong>62.6</strong> GB/s &middot; Adler32 <strong>63.6</strong> GB/s (1.03&times;) &middot; XXH64 <strong>19.8</strong> GB/s (1.42&times;)</td>
          <td><span class="bench-ratio win"><strong>5 formats</strong></span></td>
        </tr>
      </tfoot>
    </table>
  </div>
</section>

<section class="site-section" aria-labelledby="bench-repro-h">
  <h2 id="bench-repro-h">Reproduce on Your Machine</h2>
  <div class="inst-sub-cmds">
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">13-kernel native suite</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="python3 bench/native_suite/run.py --rounds=15">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>python3 bench/native_suite/run.py --rounds=15</code></pre>
    </div>
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">Built-in benchmark harness</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="super-c bench">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>super-c bench</code></pre>
    </div>
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">SIMD JSON vs simdjson, Glaze, yyjson, sonic-rs, Go sonic &amp; orjson</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="sh bench/compare/json/run.sh">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>sh bench/compare/json/run.sh</code></pre>
    </div>
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">std::compress vs liblz4, libzstd, libdeflate, zlib-ng &amp; zlib</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="sh bench/compare/compress/run.sh">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>sh bench/compare/compress/run.sh</code></pre>
    </div>
    <div class="inst-cmd-card">
      <div class="inst-cmd-head">
        <span class="inst-cmd-label">Concurrency fan-out vs Go &amp; Tokio</span>
        <button type="button" class="code-tool-btn inst-copy-btn" data-copy-text="sh bench/compare/run.sh">Copy</button>
      </div>
      <pre class="inst-cmd-pre"><code>sh bench/compare/run.sh</code></pre>
    </div>
  </div>
  <div class="site-cta-row">
    <a class="band-link" href="guides/book-16-for-the-compiler-nerds-02-lir-optimizer.html">Read Ch. 16.2: Inside the LIR Optimizer &rarr;</a>
    <a class="band-link" href="guides/book-09-testing-and-tooling-05-profiling-workflow.html">Read Ch. 9.5: Profiling with hotspot, inspect, and bench &rarr;</a>
  </div>
</section>
</main>
)";
}

/// Main `<main>` content for `status.html` (target matrix and visual timeline roadmap).
pub(package) const fn status_main_html() str<'static> {
    return M"(<main class="content site-page" id="top">
<header class="site-hero">
  <div class="hero-overline"><span class="overline-rule" aria-hidden="true"></span><span>Engineering Status</span></div>
  <h1>Status &amp; Roadmap</h1>
  <p class="site-lead">Exact target coverage from <code>src/target/table.spc</code>, what is self-hosted and fixpoint-verified today, and the engineering roadmap ahead.</p>
</header>

<section class="site-section" aria-labelledby="stat-targets-h">
  <h2 id="stat-targets-h">Target Support Matrix (11 Targets)</h2>
  <p class="site-note">All 11 targets share one data-driven target table (<code>TARGETS</code>) with native code generation (<code>a64gen</code>, <code>x64gen</code>, <code>wasmgen</code>), built-in object writers and linkers, and optional C11 output via <code>--emit-c</code>.</p>
  <div class="cmp-table-wrap">
    <table class="cmp-table">
      <thead>
        <tr>
          <th scope="col">OS</th>
          <th scope="col">Arch</th>
          <th scope="col">Target Triple</th>
          <th scope="col">Object / Linker</th>
          <th scope="col">Distribution</th>
        </tr>
      </thead>
      <tbody>
        <tr><th scope="row">macOS</th><td><code>aarch64</code></td><td><code>arm64-apple-macos11.0</code></td><td>Mach-O (built-in)</td><td><span class="status-pill ok">Prebuilt release</span></td></tr>
        <tr><th scope="row">Linux</th><td><code>x86_64</code></td><td><code>x86_64-unknown-linux-gnu</code></td><td>ELF (built-in)</td><td><span class="status-pill ok">Prebuilt release</span></td></tr>
        <tr><th scope="row">Linux</th><td><code>aarch64</code></td><td><code>aarch64-unknown-linux-gnu</code></td><td>ELF (built-in)</td><td><span class="status-pill ok">Prebuilt release</span></td></tr>
        <tr><th scope="row">Windows</th><td><code>x86_64</code></td><td><code>x86_64-w64-mingw32</code></td><td>PE/COFF (built-in)</td><td><span class="status-pill ok">Prebuilt release</span></td></tr>
        <tr><th scope="row">WASI</th><td><code>wasm32</code></td><td><code>wasm32-wasip1</code></td><td>Wasm (built-in)</td><td><span class="status-pill ok">Prebuilt release</span></td></tr>
        <tr><th scope="row">macOS</th><td><code>x86_64</code></td><td><code>x86_64-apple-macos11.0</code></td><td>Mach-O (built-in)</td><td><span class="status-pill">Cross-compile target</span></td></tr>
        <tr><th scope="row">iOS</th><td><code>aarch64</code></td><td><code>arm64-apple-ios13.0</code></td><td>Mach-O (built-in)</td><td><span class="status-pill">Cross-compile target</span></td></tr>
        <tr><th scope="row">iOS Sim</th><td><code>x86_64</code></td><td><code>x86_64-apple-ios13.0-simulator</code></td><td>Mach-O (built-in)</td><td><span class="status-pill">Cross-compile target</span></td></tr>
        <tr><th scope="row">Android</th><td><code>aarch64</code></td><td><code>aarch64-linux-android24</code></td><td>ELF (built-in)</td><td><span class="status-pill">Cross-compile target</span></td></tr>
        <tr><th scope="row">Android</th><td><code>x86_64</code></td><td><code>x86_64-linux-android24</code></td><td>ELF (built-in)</td><td><span class="status-pill">Cross-compile target</span></td></tr>
        <tr><th scope="row">Windows</th><td><code>aarch64</code></td><td><code>aarch64-w64-mingw32</code></td><td>PE/COFF (built-in)</td><td><span class="status-pill">Cross-compile target</span></td></tr>
      </tbody>
    </table>
  </div>
</section>

<section class="site-section" aria-labelledby="stat-road-h">
  <h2 id="stat-road-h">Roadmap</h2>
  <ol class="rm-timeline">
    <li class="rm-step is-done">
      <div class="rm-rail" aria-hidden="true"><span class="rm-node"></span></div>
      <article class="rm-card">
        <div class="rm-head">
          <span class="status-pill ok">Shipped &amp; Verified</span>
          <span class="rm-stage">Milestone 01</span>
        </div>
        <h3>Self-hosted compiler &amp; complete zero-LLVM toolchain</h3>
        <p>The compiler compiles itself to a byte-identical two-generation fixpoint across macOS, Linux, Windows, and WASI. Ownership, borrow checking, static contract proofs, <code>@constant_time</code>, M:N <code>launch</code> concurrency, portable SIMD, C FFI + <code>bindgen</code>, <code>inspect</code>, <code>hotspot</code>, <code>audit</code>, <code>doc</code>, and <code>lsp</code> all ship in one dependency-free binary.</p>
        <ul class="rm-chips">
          <li>2-gen byte-identical fixpoint</li>
          <li>a64gen / x64gen / wasmgen</li>
          <li>Mach-O / ELF / PE / Wasm linkers</li>
          <li>Prover + Borrowck + LSP</li>
        </ul>
      </article>
    </li>
    <li class="rm-step is-active">
      <div class="rm-rail" aria-hidden="true"><span class="rm-node"></span></div>
      <article class="rm-card">
        <div class="rm-head">
          <span class="status-pill active">In Progress &middot; Priority 1</span>
          <span class="rm-stage">Milestone 02</span>
        </div>
        <h3>Formally verify the compiler</h3>
        <p>Nearly complete CompCert-style formal verification across the critical compiler frontend and the entire native backend using Super-C&rsquo;s built-in prover, checking optimizer and codegen invariants in ~420 s on an 18-thread Apple M5 Pro.</p>
        <ul class="rm-chips">
          <li>CompCert-style verification</li>
          <li>~420 s (18 threads, M5 Pro)</li>
          <li>Frontend + full native backend</li>
        </ul>
      </article>
    </li>
    <li class="rm-step">
      <div class="rm-rail" aria-hidden="true"><span class="rm-node"></span></div>
      <article class="rm-card">
        <div class="rm-head">
          <span class="status-pill">Next &middot; Priority 2</span>
          <span class="rm-stage">Milestone 03</span>
        </div>
        <h3>Battle-test the backend on external compilers</h3>
        <p>Strip LLVM out of Clang, Rust, Odin, and other compilers, plug in Super-C&rsquo;s standalone LIR and native backend, and build and test the largest real-world projects in each ecosystem to harden code generation, register allocation, and performance.</p>
        <ul class="rm-chips">
          <li>Clang / Rust / Odin</li>
          <li>Zero-LLVM backend drop-in</li>
          <li>Largest real-world test suites</li>
        </ul>
      </article>
    </li>
    <li class="rm-step">
      <div class="rm-rail" aria-hidden="true"><span class="rm-node"></span></div>
      <article class="rm-card">
        <div class="rm-head">
          <span class="status-pill">Planned &middot; Priority 3</span>
          <span class="rm-stage">Milestone 04</span>
        </div>
        <h3>Fully self-contained standard library</h3>
        <p>Build a broad, batteries-included <code>std</code> library in the Go and Odin style so production systems compile out of the box with zero third-party dependency sprawl or package-manager hell.</p>
        <ul class="rm-chips">
          <li>Go / Odin style std</li>
          <li>No package-manager hell</li>
          <li>Self-contained batteries included</li>
        </ul>
      </article>
    </li>
  </ol>
  <div class="rm-license-bar">
    <span><strong>License:</strong> Open source under the <a href="https://github.com/AntoineBastide47/super-c/blob/main/LICENSE" target="_blank" rel="noopener">Apache License, Version 2.0</a>.</span>
    <a href="https://github.com/AntoineBastide47/super-c" target="_blank" rel="noopener">Source &amp; CI on GitHub &rarr;</a>
  </div>
</section>
</main>
)";
}
