// Embedded CSS and JavaScript assets for static HTML documentation pages.

pub(module) const fn style_css() str<'static> {
    return M"(:root {
  --bg: #f7f3eb;
  --bg-card: #fcfaf5;
  --bg-alt: #eee8dc;
  --bg-code: #f2ede3;
  --mast-bg: rgba(247, 243, 235, 0.9);
  --fg: #181614;
  --fg-muted: #5c554c;
  --fg-dim: #8a8277;
  --border: rgba(24, 22, 20, 0.13);
  --border-strong: rgba(24, 22, 20, 0.28);
  --ink-btn-bg: #181614;
  --ink-btn-fg: #f7f3eb;
  --accent: #9a4f1c;
  --accent-soft: rgba(154, 79, 28, 0.1);
  --req: #15803d;
  --ens: #1d4ed8;
  --inv: #7e22ce;
  --warn: #a16207;
  --danger: #b91c1c;
  --tok-kw: #a626a4;
  --tok-builtin-type: #a626a4;
  --tok-fn: #3b6fd8;
  --tok-type: #b57600;
  --tok-str: #3f8a42;
  --tok-num: #986801;
  --tok-cmt: #7e838c;
  --tok-attr: #b57600;
  --tok-var: #d14338;
  --tok-param: #d14338;
  --tok-prop: #d14338;
  --tok-brk-0: #b57600;
  --tok-brk-1: #a626a4;
  --tok-brk-2: #3b6fd8;
  --ed-bg: var(--bg-card);
  --hover-bg: #f4efe5;
  --hover-border: rgba(24, 22, 20, 0.24);
  --hover-sep: rgba(24, 22, 20, 0.11);
  --hover-code-bg: rgba(24, 22, 20, 0.05);
  --hover-shadow: 0 10px 30px rgba(24, 22, 20, 0.14);
  --suggest-sel-bg: #181614;
  --suggest-sel-fg: #f7f3eb;
  --suggest-match: #9a4f1c;
  --inlay-bg: rgba(138, 130, 119, 0.22);
  --inlay-fg: #6b6359;
  --ed-active-line: rgba(24, 22, 20, 0.032);
  --ed-active-line-border: rgba(24, 22, 20, 0.065);
  --ed-sel-bg: #dfccb3;
  --ed-sel-bg-blur: #ebe4d6;
  --ed-caret: #181614;
  --gut-active-fg: #181614;
  --diag-err: #dc2626;
  --diag-warn: #b45309;
  --diag-info: #9a4f1c;
  --radius: 6px;
  --radius-sm: 4px;
  --mast-h: 72px;
  --ease: cubic-bezier(0.22, 0.7, 0.25, 1);
  --font-display: "Iowan Old Style", "Baskerville", "Palatino Linotype", Georgia, "Times New Roman", serif;
  --font-sans: "Avenir Next", -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", system-ui, sans-serif;
  --font-mono: ui-monospace, "SF Mono", "JetBrains Mono", "IBM Plex Mono", SFMono-Regular, Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #0c0c0e;
    --bg-card: #131316;
    --bg-alt: #1a1a1f;
    --bg-code: #111114;
    --mast-bg: rgba(12, 12, 14, 0.88);
    --fg: #f3efe6;
    --fg-muted: #9a968e;
    --fg-dim: #68645d;
    --border: rgba(243, 239, 230, 0.11);
    --border-strong: rgba(243, 239, 230, 0.24);
    --ink-btn-bg: #f3efe6;
    --ink-btn-fg: #0c0c0e;
    --accent: #eab367;
    --accent-soft: rgba(234, 179, 103, 0.13);
    --req: #4ade80;
    --ens: #7dbcfa;
    --inv: #c084fc;
    --warn: #eab367;
    --danger: #f87171;
    --tok-kw: #c084fc;
    --tok-builtin-type: #c084fc;
    --tok-fn: #7dbcfa;
    --tok-type: #f9d949;
    --tok-str: #7cbe74;
    --tok-num: #f2a26e;
    --tok-cmt: #6f6c66;
    --tok-attr: #f9d949;
    --tok-var: #ed6a74;
    --tok-param: #ed6a74;
    --tok-prop: #ed6a74;
    --tok-brk-0: #f9d949;
    --tok-brk-1: #c084fc;
    --tok-brk-2: #7dbcfa;
    --ed-bg: #111114;
    --hover-bg: #17171c;
    --hover-border: rgba(243, 239, 230, 0.2);
    --hover-sep: rgba(243, 239, 230, 0.09);
    --hover-code-bg: rgba(243, 239, 230, 0.055);
    --hover-shadow: 0 14px 40px rgba(0, 0, 0, 0.65);
    --suggest-sel-bg: #2a241c;
    --suggest-sel-fg: #f7f3eb;
    --suggest-match: #eab367;
    --inlay-bg: rgba(154, 150, 142, 0.16);
    --inlay-fg: #9a968e;
    --ed-active-line: rgba(243, 239, 230, 0.03);
    --ed-active-line-border: rgba(243, 239, 230, 0.055);
    --ed-sel-bg: rgba(234, 179, 103, 0.24);
    --ed-sel-bg-blur: rgba(243, 239, 230, 0.1);
    --ed-caret: #f3efe6;
    --gut-active-fg: #f3efe6;
    --diag-err: #f87171;
    --diag-warn: #eab367;
    --diag-info: #7dbcfa;
  }
}
:root[data-theme="dark"] {
  --bg: #0c0c0e;
  --bg-card: #131316;
  --bg-alt: #1a1a1f;
  --bg-code: #111114;
  --mast-bg: rgba(12, 12, 14, 0.88);
  --fg: #f3efe6;
  --fg-muted: #9a968e;
  --fg-dim: #68645d;
  --border: rgba(243, 239, 230, 0.11);
  --border-strong: rgba(243, 239, 230, 0.24);
  --ink-btn-bg: #f3efe6;
  --ink-btn-fg: #0c0c0e;
  --accent: #eab367;
  --accent-soft: rgba(234, 179, 103, 0.13);
  --req: #4ade80;
  --ens: #7dbcfa;
  --inv: #c084fc;
  --warn: #eab367;
  --danger: #f87171;
  --tok-kw: #c084fc;
  --tok-builtin-type: #c084fc;
  --tok-fn: #7dbcfa;
  --tok-type: #f9d949;
  --tok-str: #7cbe74;
  --tok-num: #f2a26e;
  --tok-cmt: #6f6c66;
  --tok-attr: #f9d949;
  --tok-var: #ed6a74;
  --tok-param: #ed6a74;
  --tok-prop: #ed6a74;
  --tok-brk-0: #f9d949;
  --tok-brk-1: #c084fc;
  --tok-brk-2: #7dbcfa;
  --ed-bg: #111114;
  --hover-bg: #17171c;
  --hover-border: rgba(243, 239, 230, 0.2);
  --hover-sep: rgba(243, 239, 230, 0.09);
  --hover-code-bg: rgba(243, 239, 230, 0.055);
  --hover-shadow: 0 14px 40px rgba(0, 0, 0, 0.65);
  --suggest-sel-bg: #2a241c;
  --suggest-sel-fg: #f7f3eb;
  --suggest-match: #eab367;
  --inlay-bg: rgba(154, 150, 142, 0.16);
  --inlay-fg: #9a968e;
  --ed-active-line: rgba(243, 239, 230, 0.03);
  --ed-active-line-border: rgba(243, 239, 230, 0.055);
  --ed-sel-bg: rgba(234, 179, 103, 0.24);
  --ed-sel-bg-blur: rgba(243, 239, 230, 0.1);
  --ed-caret: #f3efe6;
  --gut-active-fg: #f3efe6;
  --diag-err: #f87171;
  --diag-warn: #eab367;
  --diag-info: #7dbcfa;
}
* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body { margin: 0; font-family: var(--font-sans); background: var(--bg); color: var(--fg); line-height: 1.65; text-rendering: optimizeLegibility; -webkit-font-smoothing: antialiased; -moz-osx-font-smoothing: grayscale; }
::selection { background: var(--accent); color: var(--ink-btn-fg); }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre { font-family: var(--font-mono); font-size: 0.88em; }
code { background: var(--bg-code); border: 1px solid var(--border); padding: 0.08em 0.34em; border-radius: var(--radius-sm); }
pre { background: var(--bg-code); border: 1px solid var(--border); border-radius: var(--radius); padding: 0.85rem 1rem; overflow-x: auto; position: relative; }
pre code { background: none; border: none; padding: 0; }
.mast { position: sticky; top: 0; z-index: 40; height: var(--mast-h); background: var(--mast-bg); backdrop-filter: blur(16px) saturate(140%); -webkit-backdrop-filter: blur(16px) saturate(140%); border-bottom: 1px solid var(--border); }
.mast-inner { max-width: 1800px; margin: 0 auto; height: 100%; padding: 0 clamp(1.25rem, 3vw, 2.75rem); display: grid; grid-template-columns: 1fr auto 1fr; align-items: center; gap: 1.5rem; }
.mast-brand { justify-self: start; display: inline-flex; align-items: center; gap: 0.72rem; color: var(--fg); white-space: nowrap; transition: opacity 0.16s ease; }
.mast-brand:hover { text-decoration: none; color: var(--fg); opacity: 0.86; }
.mast-mark { display: inline-flex; align-items: center; justify-content: center; color: var(--fg); flex-shrink: 0; }
.mast-name { font-family: var(--font-display); font-weight: 600; font-size: 1.52rem; letter-spacing: -0.042em; line-height: 1; }
.mast-nav { justify-self: center; display: flex; align-items: stretch; gap: clamp(1.35rem, 2.8vw, 2.85rem); height: 100%; }
.mast-nav a { position: relative; display: inline-flex; align-items: center; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.94rem; font-weight: 500; letter-spacing: -0.012em; padding: 0 0.1rem; transition: color 0.18s ease; }
.mast-nav a:hover { color: var(--fg); text-decoration: none; }
.mast-nav a.active { color: var(--accent); }
.mast-nav a.active::after { content: ""; position: absolute; left: 50%; bottom: -3px; width: 6px; height: 6px; background: var(--accent); transform: translateX(-50%) rotate(45deg); }
.mast-actions { justify-self: end; display: flex; align-items: center; gap: 0.6rem; }
.cmd-trigger { display: inline-flex; align-items: center; gap: 0.55rem; height: 36px; padding: 0 0.65rem 0 0.85rem; border: 1px solid var(--border); border-radius: var(--radius); background: transparent; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.84rem; font-weight: 500; cursor: pointer; transition: border-color 0.16s ease, color 0.16s ease, background 0.16s ease; }
.cmd-trigger:hover { border-color: var(--border-strong); color: var(--fg); background: var(--bg-alt); }
.cmd-trigger kbd { font-family: var(--font-mono); font-size: 0.7rem; padding: 0.1rem 0.36rem; margin-left: 0.4rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-card); color: var(--fg-dim); }
.theme-btn { width: 36px; height: 36px; border: 1px solid var(--border); border-radius: var(--radius); background: transparent; color: var(--fg-muted); cursor: pointer; display: inline-flex; align-items: center; justify-content: center; transition: border-color 0.16s ease, color 0.16s ease, background 0.16s ease; }
.theme-btn:hover { color: var(--fg); border-color: var(--border-strong); background: var(--bg-alt); }
.theme-btn .ico-sun { display: none; }
.theme-btn .ico-moon { display: block; }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) .theme-btn .ico-sun { display: block; }
  :root:not([data-theme="light"]) .theme-btn .ico-moon { display: none; }
}
:root[data-theme="dark"] .theme-btn .ico-sun { display: block; }
:root[data-theme="dark"] .theme-btn .ico-moon { display: none; }
.layout { display: grid; grid-template-columns: 316px minmax(0, 1fr); min-height: calc(100vh - var(--mast-h)); max-width: 1800px; margin: 0 auto; }
.layout.layout-home { display: block; max-width: none; margin: 0; }
.home-drawer { position: fixed; top: var(--mast-h); left: 0; bottom: 0; width: min(356px, 90vw); z-index: 60; background: var(--bg); border-right: 1px solid var(--border-strong); transform: translateX(-105%); transition: transform 0.24s var(--ease); display: flex; flex-direction: column; box-shadow: 24px 0 64px rgba(0, 0, 0, 0.45); }
.home-drawer.open { transform: translateX(0); }
.drawer-backdrop { position: fixed; inset: var(--mast-h) 0 0 0; z-index: 55; background: rgba(0, 0, 0, 0.54); backdrop-filter: blur(4px); -webkit-backdrop-filter: blur(4px); }
.drawer-backdrop[hidden] { display: none; }
.drawer-head { display: flex; align-items: center; justify-content: space-between; padding: 0.75rem 1rem; border-bottom: 1px solid var(--border); font-family: var(--font-mono); font-size: 0.74rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.1em; color: var(--fg-muted); }
.drawer-close { appearance: none; -webkit-appearance: none; width: 28px; height: 28px; border: 1px solid var(--border); border-radius: var(--radius-sm); background: transparent; color: var(--fg-muted); font-size: 1.1rem; line-height: 1; cursor: pointer; display: inline-flex; align-items: center; justify-content: center; }
.drawer-close:hover { color: var(--fg); border-color: var(--border-strong); }
.home-drawer .sidebar { position: static; height: auto; flex: 1; border-right: none; padding-top: 0.85rem; }
.sidebar { border-right: 1px solid var(--border); padding: 1.35rem 1.15rem 2.5rem; position: sticky; top: var(--mast-h); height: calc(100vh - var(--mast-h)); overflow-y: auto; background: var(--bg); }
.search-box input { width: 100%; padding: 0.48rem 0.7rem; border: 1px solid var(--border); border-radius: var(--radius-sm); background: var(--bg-card); color: var(--fg); font-family: var(--font-mono); font-size: 0.8rem; outline: none; transition: border-color 0.14s ease; }
.search-box input:focus { border-color: var(--accent); }
.search-results { margin-top: 0.45rem; border: 1px solid var(--border-strong); border-radius: var(--radius); background: var(--bg-card); max-height: 48vh; overflow-y: auto; }
.search-hit { display: block; padding: 0.72rem 0.85rem; border-bottom: 1px solid var(--border); color: var(--fg); transition: background 0.1s ease, box-shadow 0.1s ease; }
.search-hit:last-child { border-bottom: none; }
.search-hit:hover, .search-hit.selected { background: var(--bg-alt); box-shadow: inset 2px 0 0 var(--accent); text-decoration: none; }
.hit-row { display: flex; align-items: baseline; gap: 0.8rem; min-width: 0; }
.hit-kind { display: inline-block; width: 48px; font-family: var(--font-mono); font-size: 0.68rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-dim); flex-shrink: 0; }
.hit-kind-fn, .hit-kind-method { color: var(--tok-fn); }
.hit-kind-struct, .hit-kind-enum, .hit-kind-interface, .hit-kind-type { color: var(--tok-type); }
.hit-kind-const { color: var(--tok-num); }
.hit-kind-guide { color: var(--req); }
.hit-kind-module { color: var(--tok-kw); }
.hit-name { font-family: var(--font-mono); font-size: 0.88rem; font-weight: 500; color: var(--fg); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; min-width: 0; }
.hit-name mark { background: var(--accent-soft); color: var(--accent); border-radius: 2px; padding: 0 2px; font-weight: 600; }
.hit-go { margin-left: auto; font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-dim); opacity: 0; transition: opacity 0.12s ease; flex-shrink: 0; }
.search-hit:hover .hit-go, .search-hit.selected .hit-go { opacity: 1; color: var(--accent); }
.hit-sig { margin-top: 0.24rem; padding-left: calc(48px + 0.8rem); font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-dim); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
.search-hit-meta { margin-top: 0.2rem; padding-left: calc(48px + 0.8rem); font-size: 0.84rem; color: var(--fg-muted); line-height: 1.45; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.sidebar .search-hit { padding: 0.45rem 0.55rem; }
.sidebar .hit-row { gap: 0.45rem; }
.sidebar .hit-kind { width: 34px; font-size: 0.62rem; }
.sidebar .hit-name { font-size: 0.8rem; }
.sidebar .hit-sig, .sidebar .hit-go { display: none; }
.sidebar .search-hit-meta { padding-left: 0; font-size: 0.74rem; }
.sidebar h4 { margin: 1.25rem 0 0.42rem; font-family: var(--font-mono); font-size: 0.68rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.09em; color: var(--fg-dim); }
.sidebar .sidebar-head { display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; margin: 1.25rem 0 0.42rem; }
.sidebar .sidebar-head h4 { margin: 0; }
.tree-actions { display: inline-flex; align-items: center; gap: 0.2rem; flex-shrink: 0; }
.tree-act-btn { appearance: none; -webkit-appearance: none; font-family: var(--font-mono); font-size: 0.74rem; font-weight: 500; line-height: 1; padding: 0.34rem 0.6rem; border: 1px solid var(--border); border-radius: var(--radius-sm); background: transparent; color: var(--fg-muted); cursor: pointer; transition: color 0.14s ease, border-color 0.14s ease, background 0.14s ease; }
.tree-act-btn:hover { color: var(--fg); border-color: var(--border-strong); background: var(--bg-alt); }
.sidebar .tree-act-btn { width: 22px; height: 22px; padding: 0; display: inline-flex; align-items: center; justify-content: center; border-color: transparent; background: transparent; font-size: 0.88rem; }
.sidebar .tree-act-btn:hover { background: var(--bg-alt); border-color: var(--border); color: var(--fg); }
.sidebar ul { list-style: none; padding: 0; margin: 0; }
.sidebar li { margin: 0.06rem 0; }
.sidebar li a { display: flex; align-items: baseline; gap: 0.45rem; padding: 0.24rem 0.5rem; border-radius: var(--radius-sm); color: var(--fg-muted); font-size: 0.85rem; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; transition: background 0.1s ease, color 0.1s ease; }
.sidebar li.active a, .sidebar li a:hover { background: var(--bg-alt); color: var(--fg); text-decoration: none; }
.sidebar li.active a { font-weight: 600; color: var(--accent); }
.sidebar ul.tree-children { list-style: none; margin: 0.1rem 0 0.25rem 0.65rem; padding: 0 0 0 0.55rem; border-left: 1px solid var(--border); }
.tree-dir { margin: 0; }
.tree-summary, .code-tree-summary { list-style: none; list-style-type: none; }
.tree-summary::-webkit-details-marker, .code-tree-summary::-webkit-details-marker { display: none; }
.tree-summary::marker, .code-tree-summary::marker { content: ""; display: none; }
.tree-summary { display: flex; align-items: center; gap: 0.45rem; padding: 0.3rem 0.5rem; border-radius: var(--radius-sm); cursor: pointer; color: var(--fg); font-size: 0.85rem; line-height: 1.38; user-select: none; }
.tree-summary:focus-visible { outline: 1.5px solid var(--accent); outline-offset: 1px; }
.tree-summary:hover { background: var(--bg-alt); }
.tree-summary.active { background: var(--accent-soft); font-weight: 600; color: var(--accent); }
.tree-chev { width: 0.75rem; height: 0.75rem; flex-shrink: 0; display: inline-flex; align-items: center; justify-content: center; color: var(--fg-dim); }
.tree-chev::before { content: ""; display: block; width: 0.34rem; height: 0.34rem; border-right: 1.5px solid currentColor; border-bottom: 1.5px solid currentColor; transform: rotate(-45deg) translate(-1px, -1px); transition: transform 0.12s ease; }
details[open] > summary .tree-chev::before { transform: rotate(45deg) translate(-1px, -1px); }
.tree-folder, .tree-link { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-family: var(--font-mono); font-size: 0.8rem; }
.tree-folder { font-weight: 500; color: var(--fg); }
.sidebar .tree-summary a.tree-link { padding: 0; background: transparent; color: var(--fg); display: block; font-weight: 500; }
.sidebar .tree-summary a.tree-link:hover { color: var(--accent); background: transparent; text-decoration: none; }
.sidebar .tree-summary.active a.tree-link { color: var(--accent); font-weight: 600; }
.tree-count { font-family: var(--font-mono); font-size: 0.69rem; color: var(--fg-dim); margin-left: auto; flex-shrink: 0; }
.sidebar ul.tree-list > li.tree-leaf > a { padding: 0.24rem 0.45rem 0.24rem 1.45rem; font-family: var(--font-mono); font-size: 0.8rem; line-height: 1.35; }
.sidebar ul.tree-children > li.tree-leaf > a { padding: 0.22rem 0.45rem; font-family: var(--font-mono); font-size: 0.8rem; line-height: 1.35; }
.sidebar ul li.tree-leaf.active > a { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.sidebar .book-tree .tree-folder { font-family: var(--font-sans); font-size: 0.86rem; font-weight: 560; white-space: normal; overflow: visible; text-overflow: clip; line-height: 1.35; }
.sidebar .book-tree ul.tree-children { margin: 0.16rem 0 0.35rem 0.7rem; padding: 0 0 0 0.6rem; }
.sidebar .book-tree ul.tree-list > li.tree-leaf > a, .sidebar .book-tree ul.tree-children > li.tree-leaf > a { font-family: var(--font-sans); font-size: 0.84rem; line-height: 1.4; padding: 0.28rem 0.5rem; white-space: normal; overflow: visible; text-overflow: clip; }
.sidebar .book-tree ul.tree-list > li.tree-leaf > a { padding-left: 1.45rem; }
.sidebar .book-tree li { margin: 0.1rem 0; }
.chap-num { font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); flex-shrink: 0; }
.toc-kind { font-size: 0.7rem; color: var(--fg-dim); font-family: var(--font-mono); flex-shrink: 0; }
.content { padding: 2.5rem clamp(2rem, 4.5vw, 4.5rem) 5rem; max-width: 1200px; width: 100%; }
.content.narrow { max-width: 1160px; margin: 0 auto; }
.content.guide-page { max-width: 1200px; }
.content.landing { max-width: none; padding: 0 0 5rem; }
.home-stage { position: relative; overflow: hidden; padding: clamp(1.25rem, 2.6vh, 2rem) clamp(1.25rem, 3.5vw, 3rem) clamp(3rem, 6vh, 4.75rem); border-bottom: 1px solid var(--border); }
.stage-aura { position: absolute; inset: 0; pointer-events: none; background: radial-gradient(ellipse 72% 58% at 50% 6%, rgba(154, 79, 28, 0.14), rgba(154, 79, 28, 0.04) 44%, transparent 74%); }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) .stage-aura { background: radial-gradient(ellipse 72% 62% at 50% 4%, rgba(234, 179, 103, 0.16), rgba(196, 98, 42, 0.06) 44%, transparent 74%); }
}
:root[data-theme="dark"] .stage-aura { background: radial-gradient(ellipse 72% 62% at 50% 4%, rgba(234, 179, 103, 0.16), rgba(196, 98, 42, 0.06) 44%, transparent 74%); }
.stage-grid { position: absolute; inset: 0; pointer-events: none; background-image: linear-gradient(to right, var(--border) 1px, transparent 1px), linear-gradient(to bottom, var(--border) 1px, transparent 1px); background-size: 72px 72px; opacity: 0.42; -webkit-mask-image: radial-gradient(ellipse 68% 68% at 50% 28%, #000 5%, transparent 76%); mask-image: radial-gradient(ellipse 68% 68% at 50% 28%, #000 5%, transparent 76%); }
.stage-inner { position: relative; z-index: 1; max-width: 1360px; margin: 0 auto; text-align: center; }
.hero-overline { display: inline-flex; align-items: center; gap: 0.85rem; color: var(--accent); font-family: var(--font-sans); font-size: 0.72rem; font-weight: 600; letter-spacing: 0.2em; text-transform: uppercase; margin-bottom: 1.35rem; }
.overline-rule { position: relative; display: inline-block; width: 42px; height: 1px; background: linear-gradient(90deg, transparent, currentColor); }
.overline-rule::after { content: ""; position: absolute; right: 0; top: 50%; width: 5px; height: 5px; background: currentColor; transform: translate(50%, -50%) rotate(45deg); }
.home-stage h1 { margin: 0 auto 0; font-family: var(--font-display); font-size: clamp(3.35rem, 6.8vw, 6.1rem); font-weight: 400; letter-spacing: -0.052em; line-height: 0.94; color: var(--fg); text-wrap: balance; }
.home-stage h1 em { font-style: italic; color: var(--accent); font-weight: 400; }
.hero-install { display: flex; justify-content: center; margin-top: clamp(2.35rem, 4.6vh, 3.05rem); }
.btn { display: inline-flex; align-items: center; justify-content: center; gap: 0.55rem; min-height: 46px; padding: 0 1.45rem; border: 1px solid var(--border-strong); border-radius: var(--radius); background: transparent; color: var(--fg); font-family: var(--font-sans); font-size: 0.94rem; font-weight: 560; letter-spacing: -0.012em; cursor: pointer; line-height: 1.2; transition: border-color 0.18s ease, background 0.18s ease, color 0.18s ease, transform 0.22s var(--ease); }
.btn:hover { border-color: var(--fg-muted); background: var(--bg-alt); text-decoration: none; transform: translateY(-1px); }
.btn:active { transform: translateY(0); }
.btn:disabled { opacity: 0.45; cursor: not-allowed; transform: none; }
.btn-primary { background: var(--ink-btn-bg); border-color: var(--ink-btn-bg); color: var(--ink-btn-fg); font-weight: 600; }
.btn-primary:hover { background: var(--ink-btn-bg); border-color: var(--ink-btn-bg); color: var(--ink-btn-fg); opacity: 0.9; }
.hero-colophon { display: flex; flex-wrap: wrap; align-items: center; gap: 0.4rem 0.65rem; margin-top: 2rem; font-family: var(--font-mono); font-size: 0.8rem; color: var(--fg-dim); font-variant-numeric: tabular-nums; }
.hero-colophon-center { justify-content: center; padding-bottom: 1.5rem; border-bottom: 1px solid var(--border); }
.hero-colophon a { color: var(--fg-muted); transition: color 0.14s ease; }
.hero-colophon a:hover { color: var(--accent); text-decoration: none; }
.colophon-sep { color: var(--fg-dim); opacity: 0.6; }
.home-pipeline { position: relative; margin: 1rem auto 0; max-width: 1280px; text-align: left; border: 1px solid var(--border-strong); border-radius: 10px; background: var(--bg-card); box-shadow: 0 28px 80px rgba(0, 0, 0, 0.24), 0 0 0 1px rgba(234, 179, 103, 0.08); overflow: hidden; }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) .home-pipeline { box-shadow: 0 34px 96px rgba(0, 0, 0, 0.72), 0 0 96px -18px rgba(234, 179, 103, 0.22); }
}
:root[data-theme="dark"] .home-pipeline { box-shadow: 0 34px 96px rgba(0, 0, 0, 0.72), 0 0 96px -18px rgba(234, 179, 103, 0.22); }
.pipe-glow { position: absolute; inset: -1px 10% auto; height: 2px; background: linear-gradient(90deg, transparent, var(--accent), transparent); opacity: 0.9; pointer-events: none; z-index: 3; }
.pipe-rail { position: relative; display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); padding: 1.35rem 1.25rem 1.2rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.pipe-spine { position: absolute; left: 10%; right: 10%; top: 2.95rem; height: 2px; background: var(--border-strong); pointer-events: none; z-index: 1; }
.pipe-spine-fill { height: 100%; width: 0%; background: linear-gradient(90deg, var(--accent-2), var(--accent)); box-shadow: 0 0 14px rgba(234, 179, 103, 0.55); transition: width 0.28s var(--ease); }
.pipe-node { position: relative; z-index: 2; appearance: none; -webkit-appearance: none; border: 0; border-radius: 7px; background: transparent; padding: 0.25rem 0.5rem 0.45rem; display: flex; flex-direction: column; align-items: center; text-align: center; cursor: pointer; color: var(--fg-muted); transition: color 0.16s ease, background 0.16s ease; }
.pipe-node:hover { color: var(--fg); background: var(--accent-soft); }
.pipe-node:focus-visible { outline: 2px solid var(--accent); outline-offset: -2px; }
.pipe-num { font-family: var(--font-mono); font-size: 0.68rem; font-weight: 600; letter-spacing: 0.12em; color: var(--fg-dim); margin-bottom: 0.52rem; transition: color 0.16s ease; }
.pipe-dot { width: 10px; height: 10px; transform: rotate(45deg); border: 1.5px solid var(--border-strong); background: var(--bg-alt); margin-bottom: 0.72rem; transition: border-color 0.2s ease, background 0.2s ease, box-shadow 0.2s ease, transform 0.2s var(--ease); }
.pipe-node.passed .pipe-dot { border-color: var(--accent); background: var(--accent); }
.pipe-node.passed .pipe-num { color: var(--accent); }
.pipe-node.active { color: var(--fg); }
.pipe-node.active .pipe-num { color: var(--accent); }
.pipe-node.active .pipe-dot { border-color: var(--accent); background: var(--accent); transform: rotate(45deg) scale(1.22); box-shadow: 0 0 0 5px var(--accent-soft), 0 0 18px rgba(234, 179, 103, 0.7); }
.pipe-name { font-family: var(--font-sans); font-size: 0.88rem; font-weight: 600; letter-spacing: -0.015em; color: inherit; line-height: 1.25; }
.pipe-sub { font-family: var(--font-mono); font-size: 0.69rem; color: var(--fg-dim); margin-top: 0.2rem; line-height: 1.3; }
.pipe-node.active .pipe-sub { color: var(--fg-muted); }
.pipe-detail { display: grid; grid-template-columns: minmax(0, 0.92fr) minmax(0, 1.08fr); height: 432px; }
.pipe-spec { padding: 1.5rem 1.8rem 1.4rem; border-right: 1px solid var(--border); display: flex; flex-direction: column; justify-content: space-between; gap: 0.65rem; background: var(--bg-card); min-height: 0; overflow-y: auto; }
.pipe-spec-top { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; }
.pipe-step { font-family: var(--font-mono); font-size: 0.72rem; font-weight: 600; letter-spacing: 0.14em; color: var(--accent); }
.pipe-badge { font-family: var(--font-mono); font-size: 0.72rem; color: var(--req); padding: 0.14rem 0.52rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-alt); white-space: nowrap; }
.pipe-title { margin: 0.35rem 0 0.5rem; font-family: var(--font-display); font-size: clamp(1.5rem, 2.1vw, 1.98rem); font-weight: 400; letter-spacing: -0.036em; line-height: 1.08; color: var(--fg); border: 0; padding: 0; }
.pipe-desc { margin: 0; font-size: 0.92rem; line-height: 1.6; color: var(--fg-muted); }
.pipe-facts { margin: 0.65rem 0 0; border-top: 1px solid var(--border); }
.pipe-fact-row { display: grid; grid-template-columns: 88px minmax(0, 1fr); gap: 0.75rem; padding: 0.52rem 0; border-bottom: 1px solid var(--border); align-items: baseline; }
.pipe-fact-row dt { font-family: var(--font-mono); font-size: 0.7rem; text-transform: uppercase; letter-spacing: 0.09em; color: var(--fg-dim); margin: 0; }
.pipe-fact-row dd { font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg); margin: 0; line-height: 1.45; }
.pipe-deep-link { display: inline-flex; align-items: center; gap: 0.35rem; align-self: flex-start; margin-top: 0.25rem; font-family: var(--font-sans); font-size: 0.85rem; font-weight: 560; color: var(--accent); border-bottom: 1px solid transparent; padding-bottom: 2px; transition: border-color 0.16s ease; }
.pipe-deep-link:hover { border-bottom-color: var(--accent); text-decoration: none; }
.pipe-artifact { display: flex; flex-direction: column; min-width: 0; min-height: 0; background: var(--ed-bg); }
.pipe-art-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.62rem 1.05rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.pipe-art-title { display: inline-flex; align-items: center; gap: 0.6rem; min-width: 0; }
.pipe-art-name { font-family: var(--font-mono); font-size: 0.8rem; font-weight: 600; color: var(--fg); }
.pipe-art-tag { font-family: var(--font-mono); font-size: 0.7rem; color: var(--accent); padding: 0.1rem 0.48rem; border: 1px solid var(--border); border-radius: 3px; background: var(--accent-soft); white-space: nowrap; }
.pipe-arch-tabs { display: inline-flex; border: 1px solid var(--border); border-radius: var(--radius-sm); overflow: hidden; background: var(--bg-card); }
.pipe-arch-tabs[hidden] { display: none; }
.pipe-arch-btn { appearance: none; -webkit-appearance: none; border: 0; border-right: 1px solid var(--border); background: transparent; color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.72rem; font-weight: 500; padding: 0.2rem 0.62rem; cursor: pointer; }
.pipe-arch-btn:last-child { border-right: 0; }
.pipe-arch-btn:hover { color: var(--fg); }
.pipe-arch-btn.active { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.pipe-view { flex: 1; min-height: 0; padding: 0.85rem 0; overflow: auto; font-family: var(--font-mono); font-size: 13px; line-height: 1.65; color: var(--fg); }
.pipe-src-grid { display: flex; min-width: max-content; }
.pipe-src-gutter { padding: 0 12px 0 14px; text-align: right; color: var(--fg-dim); border-right: 1px solid var(--border); user-select: none; flex-shrink: 0; }
.pipe-src-code { padding: 0 18px 0 16px; white-space: pre; }
.pipe-proof-list { padding: 0.35rem 1.25rem 0.5rem; display: flex; flex-direction: column; gap: 0.55rem; }
.pipe-proof-item { display: grid; grid-template-columns: 78px minmax(0, 1fr); gap: 0.85rem; padding: 0.62rem 0.8rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); align-items: baseline; }
.pipe-proof-tag { font-family: var(--font-mono); font-size: 0.68rem; font-weight: 700; letter-spacing: 0.08em; text-transform: uppercase; color: var(--req); }
.pipe-proof-tag.accent { color: var(--accent); }
.pipe-proof-body { font-family: var(--font-mono); font-size: 0.79rem; color: var(--fg); line-height: 1.48; }
.pipe-proof-sub { display: block; margin-top: 0.14rem; font-family: var(--font-sans); font-size: 0.78rem; color: var(--fg-muted); }
.pipe-foot { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; padding: 0.72rem 1.15rem; border-top: 1px solid var(--border); background: var(--bg-alt); }
.pipe-trace { display: flex; align-items: center; flex-wrap: wrap; gap: 0.35rem; font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-dim); }
.pipe-trace-step { appearance: none; -webkit-appearance: none; border: 0; background: transparent; padding: 0.12rem 0.38rem; border-radius: 4px; font-family: inherit; font-size: inherit; color: var(--fg-dim); cursor: pointer; transition: color 0.14s ease, background 0.14s ease; }
.pipe-trace-step:hover { color: var(--fg); }
.pipe-trace-step.passed { color: var(--fg-muted); }
.pipe-trace-step.active { color: var(--accent); background: var(--accent-soft); font-weight: 600; }
.pipe-trace-arrow { color: var(--fg-dim); opacity: 0.55; user-select: none; }
.pipe-foot-actions { display: flex; align-items: center; gap: 0.45rem; flex-shrink: 0; }
.pipe-nav-btn { appearance: none; -webkit-appearance: none; border: 1px solid var(--border-strong); border-radius: var(--radius-sm); background: var(--bg-card); color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.73rem; padding: 0.24rem 0.62rem; cursor: pointer; transition: color 0.14s ease, border-color 0.14s ease; }
.pipe-nav-btn:hover:not(:disabled) { color: var(--fg); border-color: var(--accent); }
.pipe-nav-btn:disabled { opacity: 0.38; cursor: not-allowed; }
.pipe-play-link { margin-left: 0.45rem; font-family: var(--font-sans); font-size: 0.8rem; font-weight: 550; color: var(--accent); white-space: nowrap; }
.pipe-play-link:hover { text-decoration: underline; }
.home-pillars { max-width: 1560px; margin: 0 auto; padding: clamp(2.75rem, 5.5vh, 4.25rem) clamp(1.5rem, 3.5vw, 3.5rem); display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); border-bottom: 1px solid var(--border); }
.pillar { position: relative; padding: 0.35rem clamp(1.1rem, 2.2vw, 2.25rem); }
.pillar:first-child { padding-left: 0; }
.pillar:last-child { padding-right: 0; }
.pillar + .pillar::before { content: ""; position: absolute; left: 0; top: 8%; bottom: 8%; width: 1px; background: linear-gradient(transparent, var(--border-strong), transparent); }
.pillar-metric { display: flex; align-items: baseline; gap: 0.42rem; font-family: var(--font-display); line-height: 1; margin-bottom: 0.75rem; }
.pillar-metric strong { font-weight: 400; font-size: clamp(2.4rem, 3.6vw, 3.35rem); letter-spacing: -0.05em; color: var(--fg); }
.pillar-metric em { font-style: italic; font-size: clamp(1.15rem, 1.5vw, 1.45rem); color: var(--accent); }
.pillar-title { font-family: var(--font-sans); font-size: 0.96rem; font-weight: 600; letter-spacing: -0.015em; color: var(--fg); margin-bottom: 0.32rem; }
.pillar p { margin: 0; font-size: 0.86rem; line-height: 1.55; color: var(--fg-muted); }
.home-bands { max-width: 1560px; margin: 0 auto; padding: 0 clamp(1.5rem, 3.5vw, 3.5rem); }
.book-list, .guide-list, .mod-list { display: grid; grid-template-columns: 240px minmax(0, 1fr); gap: 1.5rem clamp(2rem, 4.5vw, 4.25rem); padding: clamp(2.75rem, 5.5vh, 4.25rem) 0; border-bottom: 1px solid var(--border); align-items: start; }
.mod-list { border-bottom: none; padding-bottom: 1rem; }
.band-rail { position: sticky; top: calc(var(--mast-h) + 2rem); }
.band-rail h2 { margin: 0 0 0.55rem; font-family: var(--font-display); font-size: clamp(1.75rem, 2.3vw, 2.25rem); font-weight: 400; letter-spacing: -0.038em; line-height: 1.05; color: var(--fg); }
.band-note { margin: 0; font-size: 0.88rem; line-height: 1.5; color: var(--fg-muted); }
.band-link { display: inline-flex; align-items: center; gap: 0.35rem; margin-top: 1rem; font-family: var(--font-sans); font-size: 0.86rem; font-weight: 550; color: var(--accent); border-bottom: 1px solid transparent; padding-bottom: 2px; transition: border-color 0.16s ease; }
.band-link:hover { border-bottom-color: var(--accent); text-decoration: none; }
.band-actions { display: flex; flex-wrap: wrap; gap: 0.4rem; margin-top: 1rem; }
.band-body { min-width: 0; }
.chapter-ledger { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); column-gap: clamp(1.75rem, 3.2vw, 3rem); border-top: 1px solid var(--border); }
.chapter-row { display: grid; grid-template-columns: 2.1rem minmax(0, 1fr) auto; align-items: baseline; gap: 0.25rem 0.7rem; padding: 1.1rem 0; border-bottom: 1px solid var(--border); color: var(--fg); transition: border-color 0.18s ease; }
.chapter-row:hover { border-bottom-color: var(--border-strong); text-decoration: none; }
.chapter-row-idx { font-family: var(--font-mono); font-size: 0.76rem; font-weight: 500; color: var(--fg-dim); font-variant-numeric: tabular-nums; transition: color 0.16s ease; }
.chapter-row:hover .chapter-row-idx { color: var(--accent); }
.chapter-row-main { display: flex; flex-direction: column; gap: 0.26rem; min-width: 0; }
.chapter-row-title { font-family: var(--font-sans); font-size: 1rem; font-weight: 560; letter-spacing: -0.015em; line-height: 1.3; color: var(--fg); transition: color 0.16s ease; }
.chapter-row:hover .chapter-row-title { color: var(--accent); }
.chapter-row-sum { font-size: 0.84rem; color: var(--fg-muted); line-height: 1.48; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
.chapter-row-meta { display: inline-flex; align-items: baseline; gap: 0.65rem; flex-shrink: 0; padding-left: 0.5rem; }
.chapter-row-num { font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); white-space: nowrap; font-variant-numeric: tabular-nums; }
.chapter-row-go { font-family: var(--font-mono); font-size: 0.86rem; color: var(--fg-dim); transition: transform 0.2s var(--ease), color 0.16s ease; }
.chapter-row:hover .chapter-row-go { transform: translateX(4px); color: var(--accent); }
.page-header { border-bottom: 1px solid var(--border); padding-bottom: 1.25rem; margin-bottom: 2rem; }
.page-header h1 { margin: 0.4rem 0 0.5rem; font-family: var(--font-display); font-size: clamp(2rem, 3.2vw, 2.75rem); font-weight: 400; letter-spacing: -0.038em; line-height: 1.08; }
.page-meta-row { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; }
.raw-md-link { font-family: var(--font-mono); font-size: 0.75rem; color: var(--fg-muted); border: 1px solid var(--border); padding: 0.18rem 0.55rem; border-radius: var(--radius-sm); background: transparent; }
.raw-md-link:hover { color: var(--fg); border-color: var(--border-strong); text-decoration: none; }
.breadcrumb, .subtitle, .src-loc, .muted { color: var(--fg-muted); font-size: 0.86rem; }
.breadcrumb { font-family: var(--font-mono); font-size: 0.76rem; }
.breadcrumb a { color: var(--fg-muted); }
.breadcrumb a:hover { color: var(--accent); text-decoration: none; }
.table-wrap { margin: 1.15rem 0; width: 100%; overflow-x: auto; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); -webkit-overflow-scrolling: touch; }
.table-wrap .dir-table { width: 100%; border: none; border-radius: 0; margin: 0; overflow: visible; font-size: 0.9rem; line-height: 1.5; }
.table-wrap .dir-table th { white-space: nowrap; padding: 0.65rem 1rem; }
.table-wrap .dir-table td { padding: 0.65rem 1rem; line-height: 1.5; }
.table-wrap .dir-table td:nth-child(n+3) { min-width: 240px; }
.table-wrap .dir-table tbody tr:hover { background: var(--bg-alt); }
.table-wrap .dir-table td code { white-space: nowrap; font-size: 0.83rem; }
.dir-table { width: 100%; border-collapse: collapse; background: var(--bg-card); border: 1px solid var(--border); border-radius: var(--radius); overflow: hidden; }
.dir-table th, .dir-table td { text-align: left; padding: 0.65rem 0.85rem; border-bottom: 1px solid var(--border); vertical-align: top; }
.dir-table tr:last-child td { border-bottom: none; }
.dir-table th { font-family: var(--font-mono); font-size: 0.72rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-muted); background: var(--bg-alt); }
.def-count { font-family: var(--font-mono); font-size: 0.82rem; color: var(--fg-muted); white-space: nowrap; }
.code-tree { border-top: 1px solid var(--border); border-bottom: 1px solid var(--border); background: transparent; }
.code-tree-dir { border-bottom: 1px solid var(--border); }
.code-tree-dir:last-child { border-bottom: none; }
.code-tree-summary { display: block; padding: 0.8rem 0.5rem; cursor: pointer; user-select: none; background: transparent; transition: background 0.12s ease; }
.code-tree-summary:hover { background: var(--bg-alt); }
.code-tree-head { display: flex; align-items: center; gap: 0.6rem; }
.code-tree-name, .code-tree-link, .code-tree-link code { font-family: var(--font-mono); font-weight: 560; font-size: 0.9rem; color: var(--fg); background: none; border: none; padding: 0; }
.code-tree-link:hover, .code-tree-link:hover code { color: var(--accent); text-decoration: none; }
.code-tree-head .code-row-count { margin-left: auto; }
.code-tree-summary .code-row-sum { margin-left: 1.35rem; }
.code-tree-children { padding: 0 0 0 1.25rem; border-top: 1px solid var(--border); background: transparent; }
.code-tree-children > .code-tree-dir, .code-tree-children > .code-row { border-left: 1px solid var(--border); }
.code-tree-children > .code-row:last-child, .code-tree-children > .code-tree-dir:last-child { border-bottom: none; }
.code-row { display: block; padding: 0.75rem 0.75rem; border-bottom: 1px solid var(--border); color: var(--fg); background: transparent; transition: background 0.12s ease, box-shadow 0.12s ease; }
.code-row:last-child { border-bottom: none; }
.code-row:hover { background: var(--bg-alt); box-shadow: inset 2px 0 0 var(--accent); text-decoration: none; }
.code-row-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; }
.code-row-head code { background: none; border: none; padding: 0; font-weight: 560; font-size: 0.89rem; color: var(--fg); transition: color 0.14s ease; }
.code-row:hover .code-row-head code { color: var(--accent); }
.code-row-count { font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-dim); white-space: nowrap; font-variant-numeric: tabular-nums; }
.code-row-sum { margin-top: 0.22rem; font-size: 0.84rem; color: var(--fg-muted); }
.item-group { margin: 2.25rem 0; }
.item-group > h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.45rem; font-family: var(--font-display); font-size: 1.45rem; font-weight: 400; letter-spacing: -0.028em; }
.doc-item { border: 1px solid var(--border); border-radius: var(--radius); padding: 1.05rem 1.25rem; margin: 1rem 0; background: var(--bg-card); }
.item-header { display: flex; justify-content: space-between; align-items: baseline; gap: 0.75rem; flex-wrap: wrap; }
.item-title { display: flex; align-items: baseline; gap: 0.45rem; flex-wrap: wrap; }
.item-name { margin: 0; font-size: 1.08rem; font-family: var(--font-mono); }
.anchor-link { color: var(--fg-dim); font-weight: 600; }
.sig { margin: 0.65rem 0; }
.badge { display: inline-block; font-size: 0.7rem; font-weight: 600; padding: 0.08rem 0.42rem; border-radius: 3px; border: 1px solid var(--border); font-family: var(--font-mono); text-transform: uppercase; letter-spacing: 0.03em; }
.badge-kind { background: var(--bg-alt); color: var(--fg); }
.badge-req { color: var(--req); border-color: var(--req); }
.badge-ens { color: var(--ens); border-color: var(--ens); }
.badge-inv { color: var(--inv); border-color: var(--inv); }
.badge-unsafe { color: var(--danger); border-color: var(--danger); }
.badge-const, .badge-sealed, .badge-default { color: var(--warn); border-color: var(--warn); }
.contracts { margin: 0.5rem 0 0.75rem; display: flex; flex-direction: column; gap: 0.3rem; }
.contract { display: flex; align-items: baseline; gap: 0.45rem; flex-wrap: wrap; }
.callout { border: 1px solid var(--border); border-left: 3px solid var(--accent); background: var(--bg-card); padding: 0.6rem 0.9rem; border-radius: var(--radius-sm); margin: 0.8rem 0; }
.callout-panics, .callout-safety { border-left-color: var(--danger); }
.callout-errors, .callout-ownership { border-left-color: var(--warn); }
.callout-complexity { border-left-color: var(--inv); }
.callout-label { font-family: var(--font-mono); font-size: 0.8rem; font-weight: 700; margin-right: 0.3rem; }
.sub-section { margin-top: 1rem; }
.sub-section h4 { margin: 0.5rem 0; font-family: var(--font-mono); font-size: 0.74rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-dim); }
.member-list { list-style: none; padding: 0; margin: 0; }
.member-list li { padding: 0.4rem 0; border-top: 1px solid var(--border); }
.method-item { border-top: 1px solid var(--border); padding: 0.7rem 0; }
.method-head { display: flex; align-items: baseline; gap: 0.5rem; flex-wrap: wrap; }
.method-head .sig { flex: 1; margin: 0; }
.conformance-item { border-top: 1px solid var(--border); padding: 0.65rem 0; }
.guide-body h2 { border-bottom: 1px solid var(--border); padding-bottom: 0.4rem; margin-top: 2.35rem; font-family: var(--font-display); font-size: 1.65rem; font-weight: 400; letter-spacing: -0.03em; }
.guide-body h3, .guide-body h4 { margin-top: 1.55rem; letter-spacing: -0.015em; }
.guide-body blockquote { border-left: 2px solid var(--accent); margin: 1.1rem 0; padding: 0.25rem 1.05rem; color: var(--fg-muted); }
.guide-body hr { border: 0; border-top: 1px solid var(--border); margin: 1.85rem 0; }
.guide-body table { margin: 1rem 0; }
.guide-body .table-wrap table { margin: 0; }
.code-wrap { position: relative; margin: 1rem 0; }
.code-wrap > pre { margin: 0; }
.code-wrap.code-wrap-sc { border: 1px solid var(--border); border-radius: var(--radius); background: var(--ed-bg); overflow: clip; }
.code-wrap.code-wrap-sc .code-pane-head { position: sticky; top: var(--mast-h); z-index: 12; padding: 0.34rem 0.7rem; background: var(--bg-alt); border-top-left-radius: calc(var(--radius) - 1px); border-top-right-radius: calc(var(--radius) - 1px); }
.code-wrap.code-wrap-sc .play-editor-wrap.play-editor-readonly { min-height: 0; flex: none; border-bottom-left-radius: calc(var(--radius) - 1px); border-bottom-right-radius: calc(var(--radius) - 1px); }
.code-wrap.code-wrap-sc.has-output .play-editor-wrap.play-editor-readonly { border-bottom-left-radius: 0; border-bottom-right-radius: 0; }
.code-wrap.code-wrap-sc .play-editor-readonly .play-editor-stage { min-height: 0; cursor: text; }
.code-wrap.code-wrap-sc .play-editor-readonly .play-gutter { padding: 10px 10px 10px 6px; min-width: 42px; }
.code-wrap.code-wrap-sc .play-editor-readonly .play-highlight { padding: 10px 14px; pointer-events: auto; user-select: text; }
.code-wrap.code-wrap-sc .code-output { border: 0; border-top: 1px solid var(--border); border-radius: 0 0 calc(var(--radius) - 1px) calc(var(--radius) - 1px); }
.code-wrap.has-output > pre { border-bottom-left-radius: 0; border-bottom-right-radius: 0; border-bottom: 0; }
.code-tools { position: absolute; top: 0.45rem; right: 0.45rem; display: flex; align-items: center; gap: 0.3rem; z-index: 2; }
.code-tools-inline { display: flex; align-items: center; gap: 0.3rem; }
.code-tool-btn { display: inline-flex; align-items: center; justify-content: center; gap: 0.28rem; font-family: var(--font-mono); font-size: 0.72rem; line-height: 1.1; padding: 0.22rem 0.52rem; border: 1px solid var(--border); border-radius: var(--radius-sm); background: var(--bg-card); color: var(--fg-muted); cursor: pointer; transition: border-color 0.12s ease, color 0.12s ease, background 0.12s ease; }
.code-tool-btn:hover:not(:disabled) { color: var(--fg); border-color: var(--border-strong); background: var(--bg-alt); }
.code-tool-btn:disabled { opacity: 0.55; cursor: wait; }
.code-tool-run, .code-tool-play { color: var(--ink-btn-fg); border-color: var(--ink-btn-bg); background: var(--ink-btn-bg); font-weight: 600; }
.code-tool-run:hover:not(:disabled), .code-tool-play:hover:not(:disabled) { opacity: 0.85; color: var(--ink-btn-fg); background: var(--ink-btn-bg); border-color: var(--ink-btn-bg); }
.code-tool-copy { padding: 0.22rem 0.36rem; min-width: 26px; min-height: 24px; }
.code-tool-copy svg { display: block; width: 14px; height: 14px; }
.code-tool-copy.copied { color: var(--req); border-color: var(--req); }
.code-output { border: 1px solid var(--border); border-bottom-left-radius: var(--radius); border-bottom-right-radius: var(--radius); background: var(--bg-code); overflow: hidden; }
.code-output[hidden] { display: none; }
.code-output-head { display: flex; align-items: center; justify-content: space-between; gap: 0.5rem; padding: 0.3rem 0.75rem; background: var(--bg-card); border-bottom: 1px solid var(--border); font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-muted); }
.code-output-status { font-weight: 500; }
.code-output-status.ok { color: var(--req); }
.code-output-status.err { color: var(--danger); }
.code-output-status.warn { color: var(--warn); }
.code-output-status.busy { color: var(--accent); }
.code-output-close { border: 0; background: transparent; color: var(--fg-muted); cursor: pointer; font-size: 0.92rem; line-height: 1; padding: 0.05rem 0.32rem; border-radius: 3px; }
.code-output-close:hover { color: var(--fg); background: var(--bg-alt); }
.code-output-body { margin: 0; padding: 0.65rem 0.9rem; font-family: var(--font-mono); font-size: 0.83rem; line-height: 1.5; white-space: pre-wrap; overflow-x: auto; max-height: 320px; overflow-y: auto; border: 0; border-radius: 0; background: transparent; color: var(--fg); }
.code-output-stderr { color: var(--danger); }
.code-output-empty { color: var(--fg-muted); font-style: italic; }
.chapter-pager { margin-top: 3rem; padding-top: 1.25rem; border-top: 1px solid var(--border); display: grid; grid-template-columns: 1fr 1fr; gap: 0.85rem; }
.pager-link { display: flex; flex-direction: column; gap: 0.22rem; padding: 0.95rem 1.1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); color: var(--fg); transition: border-color 0.14s ease, background 0.14s ease; }
.pager-link:hover { border-color: var(--border-strong); background: var(--bg-alt); text-decoration: none; }
.pager-next { text-align: right; }
.pager-dir { font-family: var(--font-mono); font-size: 0.72rem; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-dim); }
.pager-title { font-weight: 600; font-size: 0.94rem; }
.content.narrow.search-shell { max-width: 1800px; padding: clamp(2.5rem, 6vh, 4.25rem) clamp(1.25rem, 3vw, 2.75rem) 5rem; }
.search-hero { display: flex; align-items: flex-end; justify-content: space-between; gap: 1rem 2rem; flex-wrap: wrap; margin-bottom: 2.25rem; }
.search-hero-left .hero-overline { margin-bottom: 0.85rem; }
.search-hero h1 { margin: 0; font-family: var(--font-display); font-size: clamp(2.75rem, 5vw, 4.1rem); font-weight: 400; letter-spacing: -0.048em; line-height: 0.96; color: var(--fg); }
.search-corpus { margin: 0 0 0.35rem; font-family: var(--font-mono); font-size: 0.8rem; color: var(--fg-dim); font-variant-numeric: tabular-nums; }
.search-bar { display: flex; align-items: center; gap: 0.85rem; padding: 0.7rem 0; border-bottom: 1.5px solid var(--border-strong); transition: border-color 0.18s ease; }
.search-bar:focus-within { border-bottom-color: var(--accent); }
.search-input-ico { color: var(--fg-dim); flex-shrink: 0; transition: color 0.16s ease; }
.search-bar:focus-within .search-input-ico { color: var(--accent); }
.search-bar input { flex: 1; min-width: 0; padding: 0.25rem 0; font-family: var(--font-sans); font-size: clamp(1.08rem, 1.7vw, 1.35rem); font-weight: 450; letter-spacing: -0.015em; border: none; outline: none; background: transparent; color: var(--fg); }
.search-bar input::placeholder { color: var(--fg-dim); }
.search-clear-btn { appearance: none; -webkit-appearance: none; width: 28px; height: 28px; border: 1px solid var(--border); border-radius: var(--radius-sm); background: transparent; color: var(--fg-muted); font-size: 1.05rem; line-height: 1; cursor: pointer; display: inline-flex; align-items: center; justify-content: center; flex-shrink: 0; transition: color 0.14s ease, border-color 0.14s ease; }
.search-clear-btn[hidden] { display: none; }
.search-clear-btn:hover { color: var(--fg); border-color: var(--border-strong); }
.kind-pills { display: flex; flex-wrap: wrap; gap: 0.25rem 1.55rem; border-bottom: 1px solid var(--border); margin-top: 0.35rem; }
.kind-pill { display: inline-flex; align-items: baseline; gap: 0.42rem; padding: 0.72rem 0; margin-bottom: -1px; border: none; border-bottom: 2px solid transparent; background: transparent; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.86rem; font-weight: 500; cursor: pointer; transition: color 0.16s ease, border-color 0.16s ease; }
.kind-pill:hover { color: var(--fg); }
.kind-pill.active { color: var(--fg); border-bottom-color: var(--accent); font-weight: 600; }
.kind-count { font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); font-variant-numeric: tabular-nums; }
.kind-pill.active .kind-count { color: var(--accent); }
.kind-count:empty { display: none; }
.search-meta-bar { display: flex; align-items: center; justify-content: space-between; gap: 1rem; flex-wrap: wrap; margin: 1.25rem 0 0.5rem; }
.search-page-meta { margin: 0; font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-dim); }
.search-keys { display: inline-flex; align-items: center; gap: 1rem; font-family: var(--font-mono); font-size: 0.72rem; color: var(--fg-dim); }
.search-keys kbd { display: inline-block; padding: 0.05rem 0.34rem; margin-right: 0.2rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-card); color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.68rem; }
.search-page-results { border-top: 1px solid var(--border); }
.search-page-results:empty { display: none; }
.search-page-results .search-hit { padding: 0.9rem 0.65rem; }
.search-group-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; padding: 1.55rem 0.65rem 0.55rem; border-bottom: 1px solid var(--border); }
.search-group-head:first-child { padding-top: 0.85rem; }
.search-group-title { font-family: var(--font-mono); font-size: 0.72rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.11em; color: var(--accent); }
.search-group-more { appearance: none; -webkit-appearance: none; border: 0; background: transparent; padding: 0; font-family: var(--font-mono); font-size: 0.74rem; color: var(--fg-muted); cursor: pointer; transition: color 0.14s ease; }
.search-group-more:hover { color: var(--accent); }
.search-empty { padding: 3rem 1.5rem; text-align: center; font-family: var(--font-mono); font-size: 0.86rem; color: var(--fg-muted); }
.cmd-backdrop { position: fixed; inset: 0; background: rgba(0, 0, 0, 0.64); backdrop-filter: blur(8px); -webkit-backdrop-filter: blur(8px); z-index: 100; display: flex; align-items: flex-start; justify-content: center; padding: 11vh 1rem 1rem; }
.cmd-backdrop[hidden] { display: none; }
.cmd-modal { width: 100%; max-width: 660px; background: var(--bg-card); border: 1px solid var(--border-strong); border-radius: var(--radius); box-shadow: 0 28px 72px rgba(0, 0, 0, 0.58); overflow: hidden; }
.cmd-input-row { display: flex; align-items: center; border-bottom: 1px solid var(--border); padding: 0.8rem 1rem; gap: 0.7rem; }
.cmd-input-row svg { color: var(--fg-dim); flex-shrink: 0; }
.cmd-input-row input { flex: 1; border: none; outline: none; background: transparent; color: var(--fg); font-size: 0.98rem; font-family: var(--font-sans); }
.cmd-input-row kbd { font-family: var(--font-mono); font-size: 0.7rem; padding: 0.08rem 0.35rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-alt); color: var(--fg-muted); }
.cmd-list { max-height: 54vh; overflow-y: auto; }
.cmd-foot { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.5rem 1rem; border-top: 1px solid var(--border); background: var(--bg-alt); font-family: var(--font-mono); font-size: 0.7rem; color: var(--fg-dim); }
.cmd-foot kbd { padding: 0.04rem 0.28rem; margin-right: 0.16rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-card); color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.66rem; }
.cmd-empty { padding: 1.75rem 1rem; color: var(--fg-muted); font-family: var(--font-mono); font-size: 0.84rem; text-align: center; }
.play-shell { max-width: 1800px; margin: 0 auto; padding: 1rem clamp(1.25rem, 3vw, 2.75rem) 1.5rem; display: flex; flex-direction: column; gap: 0.85rem; min-height: calc(100vh - var(--mast-h)); }
.play-toolbar { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; flex-wrap: wrap; }
.play-toolbar-left, .play-toolbar-actions { display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap; }
.play-title { margin: 0; font-family: var(--font-display); font-size: 1.5rem; font-weight: 400; letter-spacing: -0.03em; }
.play-toolbar .btn { min-height: 34px; padding: 0 0.85rem; font-size: 0.84rem; }
.play-select { padding: 0.42rem 0.65rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-size: 0.88rem; font-family: var(--font-sans); }
.play-inspect-panel { display: flex; flex-direction: column; flex: 1; min-height: 0; overflow: hidden; }
.play-inspect-panel[hidden] { display: none; }
.play-inspect-bar { display: flex; align-items: center; gap: 0.5rem; flex-wrap: wrap; padding: 0.42rem 0.7rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.play-stage-group { display: inline-flex; align-items: center; border: 1px solid var(--border); border-radius: 6px; overflow: hidden; background: var(--bg-card); }
.play-stage-btn { appearance: none; -webkit-appearance: none; padding: 0.25rem 0.58rem; border: none; border-right: 1px solid var(--border); background: transparent; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.78rem; font-weight: 500; cursor: pointer; }
.play-stage-btn:last-child { border-right: none; }
.play-stage-btn:hover { color: var(--fg); }
.play-stage-btn.active { background: var(--accent-soft); color: var(--accent); font-weight: 600; }
.play-select-sm { padding: 0.26rem 0.5rem; font-size: 0.8rem; font-family: var(--font-mono); }
.play-flags-input { flex: 1; min-width: 150px; padding: 0.26rem 0.55rem; border: 1px solid var(--border); border-radius: 6px; background: var(--bg-card); color: var(--fg); font-family: var(--font-mono); font-size: 0.8rem; }
.play-flags-input:focus { outline: none; border-color: var(--accent); }
.play-banner { padding: 0.65rem 0.9rem; border: 1px solid var(--warn); border-radius: 6px; background: var(--bg-alt); color: var(--fg); font-size: 0.88rem; }
.play-workspace { display: grid; grid-template-columns: minmax(0, 1.05fr) minmax(0, 0.95fr); gap: 0.85rem; flex: 1; min-height: 540px; }
.play-pane { display: flex; flex-direction: column; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); overflow: hidden; }
.play-pane-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.45rem 0.8rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); font-size: 0.82rem; }
.play-pane-title-group { display: inline-flex; align-items: center; gap: 0.45rem; }
.play-pane-label { font-family: var(--font-mono); font-weight: 600; }
.play-lsp-badge { appearance: none; -webkit-appearance: none; font-family: var(--font-mono); font-size: 0.72rem; line-height: 1.1; padding: 0.16rem 0.48rem; border-radius: 999px; border: 1px solid var(--border); background: var(--bg-card); color: var(--fg-muted); cursor: pointer; }
.play-lsp-badge.lsp-ok { color: var(--req); border-color: var(--req); }
.play-lsp-badge.lsp-warn { color: var(--warn); border-color: var(--warn); }
.play-lsp-badge.lsp-err { color: var(--danger); border-color: var(--danger); }
.play-lsp-badge.lsp-busy { color: var(--accent); border-color: var(--accent); }
.play-mini-btn { appearance: none; -webkit-appearance: none; font-family: var(--font-sans); font-size: 0.73rem; line-height: 1.1; padding: 0.16rem 0.45rem; border-radius: 4px; border: 1px solid var(--border); background: transparent; color: var(--fg-muted); cursor: pointer; }
.play-mini-btn.active { background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }
.play-mini-btn:hover { color: var(--fg); border-color: var(--accent); }
.play-status { font-family: var(--font-mono); font-size: 0.78rem; color: var(--fg-muted); }
.play-status.status-ok { color: var(--req); }
.play-status.status-warn { color: var(--warn); }
.play-status.status-err { color: var(--danger); }
.play-status.status-busy { color: var(--accent); }
.play-metrics { font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-muted); white-space: nowrap; flex-shrink: 0; }
.play-editor-wrap { position: relative; display: flex; flex: 1; min-height: 480px; overflow: hidden; background: var(--ed-bg); }
.play-gutter { margin: 0; padding: 14px 10px 14px 8px; min-width: 50px; text-align: right; color: var(--fg-muted); background: var(--ed-bg); border: none; border-right: 1px solid var(--border); border-radius: 0; font-family: var(--font-mono); font-size: 13.5px; line-height: 22px; user-select: none; overflow: hidden; flex-shrink: 0; }
.gut-line { position: relative; height: 22px; line-height: 22px; padding-left: 10px; }
.gut-line.gut-active { color: var(--gut-active-fg); font-weight: 600; }
.gut-line.gut-err::before, .gut-line.gut-warn::before { content: ""; position: absolute; left: 1px; top: 50%; width: 6px; height: 6px; border-radius: 50%; transform: translateY(-50%); }
.gut-line.gut-err::before { background: var(--diag-err); }
.gut-line.gut-warn::before { background: var(--diag-warn); }
.play-editor-stage { position: relative; flex: 1; min-width: 0; min-height: 480px; overflow: auto; cursor: text; background: var(--ed-bg); }
.play-editor-stage.ctrl-link-mode { cursor: pointer; }
.play-surface { position: relative; min-width: 100%; min-height: 100%; width: max-content; }
.play-sel-layer { position: absolute; inset: 0; pointer-events: none; z-index: 0; }
.ed-active-line { position: absolute; left: 0; right: 0; height: 22px; background: var(--ed-active-line); box-shadow: inset 0 1px 0 var(--ed-active-line-border), inset 0 -1px 0 var(--ed-active-line-border); }
.ed-sel { position: absolute; height: 22px; background: var(--ed-sel-bg-blur); border-radius: 2px; }
.play-editor-stage.focused .ed-sel { background: var(--ed-sel-bg); }
.ed-def-link { position: absolute; height: 20px; border-bottom: 1.5px solid var(--accent); pointer-events: none; }
.play-highlight { position: relative; z-index: 1; margin: 0; padding: 14px 16px; border: none; border-radius: 0; background: transparent; color: var(--fg); font-family: var(--font-mono); font-size: 13.5px; font-weight: 400; line-height: 22px; letter-spacing: normal; word-spacing: normal; font-variant-ligatures: none; tab-size: 4; white-space: pre; pointer-events: none; user-select: none; box-sizing: border-box; }
.ed-line { height: 22px; line-height: 22px; white-space: pre; }
.inlay-slot { display: inline; padding: 0 3px; user-select: none; pointer-events: none; }
.inlay-hint { display: inline; padding: 1px 4px; border-radius: 3px; background: var(--inlay-bg); color: var(--inlay-fg); font-family: var(--font-mono); font-size: 0.88em; font-style: normal; font-weight: 400; line-height: 1; vertical-align: baseline; }
.play-caret { position: absolute; z-index: 2; width: 2px; height: 20px; margin-top: 1px; background: var(--ed-caret); pointer-events: none; animation: sc-caret-blink 1.06s steps(1, end) infinite; }
.play-caret.typing { animation: none; opacity: 1; }
.play-caret[hidden] { display: none; }
@keyframes sc-caret-blink { 0%, 50% { opacity: 1; } 50.01%, 100% { opacity: 0; } }
.play-code-input { position: absolute; top: 14px; left: 16px; width: 2px; height: 22px; padding: 0; margin: 0; border: 0; outline: none; resize: none; background: transparent; color: transparent; caret-color: transparent; opacity: 0; pointer-events: none; overflow: hidden; white-space: pre; overflow-wrap: normal; z-index: 0; }
.tok-kw { color: var(--tok-kw); }
.tok-builtin-type { color: var(--tok-builtin-type); }
.tok-fn, .tok-method { color: var(--tok-fn); }
.tok-type, .tok-enum, .tok-iface, .tok-tparam, .tok-ns { color: var(--tok-type); }
.tok-enum-mem, .tok-prop { color: var(--tok-prop); }
.tok-str { color: var(--tok-str); }
.tok-num { color: var(--tok-num); }
.tok-cmt { color: var(--tok-cmt); font-style: italic; }
.tok-attr { color: var(--tok-attr); }
.tok-var { color: var(--tok-var); }
.tok-param { color: var(--tok-param); }
.tok-brk-0 { color: var(--tok-brk-0); }
.tok-brk-1 { color: var(--tok-brk-1); }
.tok-brk-2 { color: var(--tok-brk-2); }
.diag-err { text-decoration: underline wavy var(--diag-err); text-decoration-thickness: 1.5px; text-underline-offset: 2px; }
.diag-warn { text-decoration: underline wavy var(--diag-warn); text-decoration-thickness: 1.5px; text-underline-offset: 2px; }
.diag-info { text-decoration: underline dotted var(--diag-info); text-underline-offset: 2px; }
.play-popover { position: fixed; z-index: 200; background: var(--hover-bg); border: 1px solid var(--hover-border); border-radius: 4px; box-shadow: var(--hover-shadow); color: var(--fg); font-family: var(--font-sans); font-size: 13px; line-height: 1.45; }
.play-popover[hidden] { display: none; }
.play-hover { padding: 0; width: max-content; min-width: 180px; max-width: min(560px, calc(100vw - 24px)); max-height: min(360px, calc(100vh - 32px)); overflow-y: auto; pointer-events: auto; user-select: text; }
.hover-row { padding: 6px 10px; }
.hover-row + .hover-row { border-top: 1px solid var(--hover-sep); }
.hover-row-code { padding: 6px 10px; }
.play-hover pre, .comp-doc pre, .play-sig pre { margin: 0; padding: 0; border: none; border-radius: 0; background: transparent; overflow-x: auto; font-family: var(--font-mono); font-size: 12.5px; line-height: 1.45; white-space: pre-wrap; word-break: break-word; }
.play-hover pre code, .comp-doc pre code, .play-sig pre code { background: transparent; padding: 0; border: none; border-radius: 0; font-size: inherit; color: var(--fg); }
.hover-layout { font-family: var(--font-mono); font-size: 12px; color: var(--fg-muted); display: flex; flex-wrap: wrap; gap: 0.75rem; }
.hover-md { font-size: 13px; line-height: 1.5; color: var(--fg); }
.hover-md p { margin: 0 0 6px; }
.hover-md p:last-child { margin-bottom: 0; }
.hover-md h1, .hover-md h2, .hover-md h3 { margin: 6px 0 4px; font-size: 13px; font-weight: 600; color: var(--fg); }
.hover-md h1:first-child, .hover-md h2:first-child, .hover-md h3:first-child { margin-top: 0; }
.hover-md ul { margin: 4px 0 6px; padding-left: 18px; }
.hover-md li { margin: 2px 0; }
.hover-md code { font-family: var(--font-mono); font-size: 12px; background: var(--hover-code-bg); padding: 1px 4px; border-radius: 3px; color: var(--fg); }
.hover-md .hover-ref { color: var(--accent); background: var(--hover-code-bg); font-family: var(--font-mono); font-size: 12px; padding: 1px 4px; border-radius: 3px; }
.hover-md pre.hover-example { margin: 6px 0; padding: 6px 8px; background: var(--hover-code-bg); border-radius: 3px; border: 1px solid var(--hover-sep); }
.hover-md pre.hover-example:last-child { margin-bottom: 0; }
.hover-diag { display: flex; align-items: baseline; gap: 6px; font-family: var(--font-sans); font-size: 12.5px; line-height: 1.45; border-left: 3px solid transparent; }
.hover-diag-err { border-left-color: var(--diag-err); }
.hover-diag-warn { border-left-color: var(--diag-warn); }
.hover-diag-info { border-left-color: var(--diag-info); }
.hover-diag-msg { color: var(--fg); word-break: break-word; }
.hover-diag-src { color: var(--fg-muted); font-size: 11.5px; white-space: nowrap; }
.play-sig { padding: 0; width: max-content; min-width: 180px; max-width: min(560px, calc(100vw - 24px)); pointer-events: none; }
.sig-head { display: flex; align-items: baseline; gap: 8px; }
.sig-index { font-family: var(--font-mono); font-size: 11px; color: var(--fg-muted); flex-shrink: 0; }
.sig-active { font-weight: 700; color: var(--suggest-match); }
.play-complete { display: flex; align-items: stretch; padding: 0; overflow: hidden; max-width: min(740px, calc(100vw - 24px)); }
.comp-list { min-width: 260px; max-width: 420px; max-height: 264px; overflow-y: auto; padding: 3px 0; flex-shrink: 0; }
.comp-doc { width: 300px; max-height: 264px; overflow-y: auto; border-left: 1px solid var(--hover-sep); background: var(--hover-bg); padding: 0; }
.comp-doc[hidden] { display: none; }
.comp-item { appearance: none; -webkit-appearance: none; width: 100%; height: 24px; display: flex; align-items: center; gap: 7px; padding: 0 10px 0 7px; border: none; border-radius: 0; background: transparent; color: var(--fg); font-family: var(--font-mono); font-size: 12.5px; text-align: left; cursor: pointer; }
.comp-item:hover { background: var(--hover-code-bg); }
.comp-item.selected, .comp-item.selected:hover { background: var(--suggest-sel-bg); color: var(--suggest-sel-fg); }
.comp-item.selected .comp-detail { color: rgba(255, 255, 255, 0.82); }
.comp-item.selected .comp-match { color: #75beff; }
.comp-kind { width: 18px; height: 18px; display: inline-flex; align-items: center; justify-content: center; font-family: var(--font-mono); font-size: 10px; font-weight: 700; border-radius: 3px; flex-shrink: 0; background: var(--hover-code-bg); color: var(--fg-muted); }
.comp-kind-fn { color: #b180d7; background: rgba(177, 128, 215, 0.16); }
.comp-kind-var { color: #4fc1ff; background: rgba(79, 193, 255, 0.16); }
.comp-kind-type { color: #ee9d28; background: rgba(238, 157, 40, 0.16); }
.comp-kind-kw { color: var(--tok-kw); background: rgba(255, 123, 114, 0.14); }
.comp-kind-attr { color: var(--tok-attr); background: rgba(227, 179, 65, 0.16); }
.comp-kind-mod { color: #4ec9b0; background: rgba(78, 201, 176, 0.16); }
.comp-label { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex-shrink: 0; max-width: 220px; }
.comp-match { background: transparent; color: var(--suggest-match); font-weight: 700; }
.comp-detail { margin-left: auto; padding-left: 10px; font-size: 11.5px; color: var(--fg-muted); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.play-tabs { display: flex; gap: 0.25rem; flex-wrap: wrap; }
.play-tab { display: inline-flex; align-items: center; gap: 0.35rem; padding: 0.22rem 0.6rem; border: 1px solid transparent; border-radius: 5px; background: transparent; color: var(--fg-muted); font-size: 0.8rem; font-weight: 500; cursor: pointer; font-family: var(--font-sans); }
.play-tab.active { background: var(--bg-card); color: var(--fg); border-color: var(--border); }
.play-prob-count { font-family: var(--font-mono); font-size: 0.72rem; padding: 0.02rem 0.36rem; border-radius: 999px; background: var(--bg-alt); color: var(--fg-muted); }
.play-prob-count.has-err { background: rgba(241, 76, 76, 0.18); color: var(--diag-err); }
.play-prob-count.has-warn { background: rgba(204, 167, 0, 0.18); color: var(--diag-warn); }
.play-problems { flex: 1; overflow-y: auto; background: var(--bg-card); padding: 4px 0; }
.play-prob-empty { padding: 12px 14px; color: var(--fg-muted); font-size: 12.5px; }
.play-prob-file { display: flex; align-items: center; gap: 6px; padding: 4px 10px; font-family: var(--font-sans); font-size: 12.5px; font-weight: 600; color: var(--fg); }
.play-prob-file-badge { margin-left: auto; font-family: var(--font-mono); font-size: 11px; padding: 0 6px; border-radius: 999px; background: var(--hover-code-bg); color: var(--fg-muted); }
.play-prob-row { appearance: none; -webkit-appearance: none; width: 100%; display: flex; align-items: baseline; gap: 7px; padding: 4px 12px 4px 24px; border: none; background: transparent; color: var(--fg); text-align: left; cursor: pointer; font-family: var(--font-sans); font-size: 12.5px; line-height: 1.4; }
.play-prob-row:hover { background: var(--hover-code-bg); }
.prob-icon { width: 15px; height: 15px; display: inline-flex; align-items: center; justify-content: center; border-radius: 50%; font-size: 10px; font-weight: 700; flex-shrink: 0; line-height: 1; }
.prob-icon-err { color: var(--diag-err); border: 1.5px solid var(--diag-err); }
.prob-icon-warn { color: var(--diag-warn); font-size: 12px; }
.prob-icon-info { color: var(--diag-info); border: 1.5px solid var(--diag-info); }
.prob-msg { color: var(--fg); word-break: break-word; }
.prob-src { color: var(--fg-muted); font-size: 11.5px; white-space: nowrap; }
.prob-loc { margin-left: auto; padding-left: 8px; font-family: var(--font-mono); font-size: 11.5px; color: var(--fg-muted); flex-shrink: 0; white-space: nowrap; }
.play-output { flex: 1; margin: 0; border: none; border-radius: 0; background: var(--bg-card); padding: 0.9rem 1rem; font-size: 0.86rem; line-height: 1.55; white-space: pre-wrap; word-break: break-word; overflow: auto; }
.play-hotspot { white-space: pre; word-break: normal; font-size: 0.8rem; line-height: 1.5; }
.play-inspect { flex: 1; overflow: auto; background: var(--ed-bg); color: var(--fg); font-family: var(--font-mono); font-size: 12.5px; line-height: 1.55; padding: 8px 0; white-space: pre; }
.code-inspect-panel { display: flex; flex-direction: column; }
.code-inspect-panel[hidden] { display: none; }
.code-inspect-body { max-height: 440px; }
.code-output-body[hidden] { display: none; }
.code-wrap .play-highlight > .ed-line { border-left: 3px solid transparent; padding-left: 4px; margin-left: -7px; transition: background-color 60ms linear; }
.play-inspect[hidden] { display: none; }
.play-inspect-empty { padding: 12px 14px; color: var(--fg-muted); font-family: var(--font-sans); font-size: 0.86rem; white-space: normal; }
.ins-line { display: flex; align-items: baseline; padding: 0 12px 0 8px; min-height: 19px; border-left: 3px solid transparent; transition: background-color 60ms linear; }
.ins-line[data-src-line] { cursor: pointer; }
.ins-ln { display: inline-block; width: 32px; flex-shrink: 0; color: var(--fg-muted); font-size: 11px; text-align: right; margin-right: 10px; user-select: none; opacity: 0.72; }
.ins-code { flex: 1; white-space: pre; }
.ins-fn-hdr { color: var(--tok-fn); font-weight: 600; }
.ins-off { color: var(--fg-muted); }
.ins-op { color: var(--tok-kw); }
.ins-reg { color: var(--tok-var); }
.ins-num { color: var(--tok-num); }
.ins-str { color: var(--tok-str); }
.ins-sym { color: var(--tok-type); }
.ins-cmt { color: var(--tok-cmt); font-style: italic; }
.ed-gb-band { position: absolute; left: 0; right: 0; height: 22px; pointer-events: none; border-left: 3px solid transparent; }
.gb-c0 { background: rgba(97, 175, 239, 0.11); }
.gb-c1 { background: rgba(152, 195, 121, 0.11); }
.gb-c2 { background: rgba(229, 192, 123, 0.11); }
.gb-c3 { background: rgba(198, 120, 221, 0.11); }
.gb-c4 { background: rgba(86, 182, 194, 0.11); }
.gb-c5 { background: rgba(224, 108, 117, 0.11); }
.gb-c6 { background: rgba(209, 154, 102, 0.11); }
.gb-c7 { background: rgba(140, 175, 255, 0.11); }
.gb-c0.gb-active { background: rgba(97, 175, 239, 0.28); border-left-color: #61afef; }
.gb-c1.gb-active { background: rgba(152, 195, 121, 0.28); border-left-color: #98c379; }
.gb-c2.gb-active { background: rgba(229, 192, 123, 0.28); border-left-color: #e5c07b; }
.gb-c3.gb-active { background: rgba(198, 120, 221, 0.28); border-left-color: #c678dd; }
.gb-c4.gb-active { background: rgba(86, 182, 194, 0.28); border-left-color: #56b6c2; }
.gb-c5.gb-active { background: rgba(224, 108, 117, 0.28); border-left-color: #e06c75; }
.gb-c6.gb-active { background: rgba(209, 154, 102, 0.28); border-left-color: #d19a66; }
.gb-c7.gb-active { background: rgba(140, 175, 255, 0.28); border-left-color: #8cafff; }
.ins-line.gb-active { filter: brightness(1.08); }
.play-local-loader { padding: 1rem; border-top: 1px solid var(--border); background: var(--bg-alt); font-size: 0.86rem; }
.play-local-loader p { margin: 0 0 0.6rem; }
.play-local-inputs { display: flex; flex-wrap: wrap; gap: 0.5rem; }
.content.site-page { max-width: 1800px; margin: 0 auto; padding: clamp(2.4rem, 5vh, 3.75rem) clamp(1.25rem, 3vw, 2.75rem) 4.5rem; }
.site-hero { padding-bottom: 2rem; border-bottom: 1px solid var(--border); margin-bottom: 2.5rem; }
.site-hero h1 { margin: 0 0 0.9rem; font-family: var(--font-display); font-size: clamp(2.35rem, 4.4vw, 3.6rem); font-weight: 400; letter-spacing: -0.044em; line-height: 1.02; color: var(--fg); text-wrap: balance; }
.site-lead { margin: 0; max-width: 68ch; font-size: 1.05rem; line-height: 1.62; color: var(--fg-muted); }
.site-section { margin-bottom: 3rem; }
.site-section:last-child { margin-bottom: 0; }
.site-section h2 { margin: 0 0 1rem; padding-bottom: 0.55rem; border-bottom: 1px solid var(--border); font-family: var(--font-display); font-size: clamp(1.5rem, 2.2vw, 1.95rem); font-weight: 400; letter-spacing: -0.032em; color: var(--fg); }
.site-section-head { display: flex; align-items: baseline; justify-content: space-between; gap: 1rem; flex-wrap: wrap; border-bottom: 1px solid var(--border); margin-bottom: 1rem; padding-bottom: 0.55rem; }
.site-section-head h2 { margin: 0; padding: 0; border: 0; }
.site-section-head .band-link { margin-top: 0; }
.site-note { margin: 0 0 1.15rem; font-size: 0.92rem; line-height: 1.6; color: var(--fg-muted); max-width: none; }
.cmp-filters { display: flex; flex-wrap: wrap; gap: 0.4rem; margin-top: 1.35rem; }
.cmp-table-wrap { overflow-x: auto; border: 1px solid var(--border-strong); border-radius: var(--radius); background: var(--bg-card); margin-bottom: 1rem; }
.cmp-table { width: 100%; border-collapse: collapse; margin: 0; font-size: 0.87rem; line-height: 1.5; }
.cmp-table th, .cmp-table td { padding: 0.72rem 0.9rem; border-bottom: 1px solid var(--border); border-right: 1px solid var(--border); text-align: left; vertical-align: top; }
.cmp-table th:last-child, .cmp-table td:last-child { border-right: 0; }
.cmp-table tbody tr:last-child th, .cmp-table tbody tr:last-child td { border-bottom: 0; }
.cmp-table thead th { background: var(--bg-alt); font-family: var(--font-mono); font-size: 0.74rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.06em; color: var(--fg-muted); white-space: nowrap; }
.cmp-table tbody th { font-weight: 600; color: var(--fg); white-space: nowrap; background: var(--bg-card); }
.cmp-table tfoot th, .cmp-table tfoot td { background: var(--bg-alt); border-top: 1px solid var(--border-strong); border-bottom: 0; font-weight: 600; }
.cmp-table.cmp-matrix { table-layout: fixed; min-width: 1020px; font-size: 0.84rem; line-height: 1.45; }
.cmp-table.cmp-matrix th, .cmp-table.cmp-matrix td { padding: 0.9rem 0.95rem; border-right: 0; overflow-wrap: break-word; }
.cmp-table.cmp-matrix th:first-child { width: 14.5%; border-right: 1px solid var(--border); }
.cmp-table.cmp-matrix thead th { padding: 0.82rem 0.95rem; font-size: 0.72rem; letter-spacing: 0.07em; white-space: normal; border-bottom: 1px solid var(--border-strong); color: var(--fg-muted); }
.cmp-table.cmp-matrix tbody th { font-weight: 560; font-size: 0.84rem; color: var(--fg-muted); white-space: normal; background: transparent; }
.cmp-table.cmp-matrix tbody tr:nth-child(even) { background: rgba(128, 128, 128, 0.032); }
.cmp-table.cmp-matrix tbody tr:hover { background: var(--bg-alt); }
.cmp-main { display: block; font-weight: 560; color: var(--fg); line-height: 1.35; }
.cmp-sub { display: block; margin-top: 0.22rem; font-size: 0.75rem; line-height: 1.42; color: var(--fg-dim); }
.cmp-table .cmp-dim { opacity: 0.28; transition: opacity 0.16s ease; }
.cmp-table .cmp-focus { background: var(--bg-alt); }
.site-card-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 1.1rem; }
.site-page-wide .site-card-grid { grid-template-columns: repeat(3, minmax(0, 1fr)); }
.site-card { padding: 1.35rem 1.45rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); display: flex; flex-direction: column; gap: 0.55rem; }
.site-card-honest { border-color: var(--border-strong); background: var(--bg-alt); }
.site-card-kicker { font-family: var(--font-mono); font-size: 0.71rem; font-weight: 600; letter-spacing: 0.1em; text-transform: uppercase; color: var(--accent); }
.site-card h3 { margin: 0; font-family: var(--font-display); font-size: 1.28rem; font-weight: 400; letter-spacing: -0.025em; color: var(--fg); line-height: 1.2; }
.site-card p { margin: 0; font-size: 0.9rem; line-height: 1.58; color: var(--fg-muted); }
.site-cta-row { display: flex; flex-wrap: wrap; gap: 0.85rem 2rem; margin-top: 1.35rem; }
.site-cta-row .band-link { margin-top: 0; }
.inst-cmd-card { border: 1px solid var(--border-strong); border-radius: var(--radius); background: var(--ed-bg); overflow: hidden; margin-bottom: 0.85rem; }
.inst-cmd-compact { margin: 0.25rem 0 0.35rem; }
.inst-cmd-head { display: flex; align-items: center; justify-content: space-between; gap: 0.75rem; padding: 0.48rem 0.85rem; border-bottom: 1px solid var(--border); background: var(--bg-alt); }
.inst-cmd-label { font-family: var(--font-mono); font-size: 0.73rem; color: var(--fg-muted); }
.inst-cmd-pre { margin: 0; padding: 0.85rem 1rem; border: 0; background: transparent; overflow-x: auto; font-family: var(--font-mono); font-size: 0.86rem; line-height: 1.5; color: var(--fg); }
.inst-cmd-pre code { background: transparent; padding: 0; border: 0; font-size: inherit; color: inherit; }
.inst-sub-cmds { display: grid; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); gap: 0.85rem; }
.inst-quick-title { display: inline-flex; align-items: center; gap: 0.7rem; flex-wrap: wrap; }
.inst-host-badge { margin-left: 0.5rem; vertical-align: middle; }
.cmp-table tbody tr.inst-row-match, .cmp-table tbody tr.inst-row-match th { background: var(--bg-alt); }
.bench-env-strip { display: flex; flex-wrap: wrap; gap: 0.45rem 1.4rem; margin-top: 1.25rem; padding: 0.72rem 1rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); font-family: var(--font-mono); font-size: 0.76rem; color: var(--fg-muted); }
.bench-env-strip strong { color: var(--fg); }
.bench-pillars { max-width: none; padding: 1.5rem 0 2.5rem; margin-bottom: 2.5rem; }
.bench-table { font-size: 0.82rem; line-height: 1.38; }
.bench-table th, .bench-table td { padding: 0.44rem 0.74rem; }
.bench-table thead th { padding: 0.5rem 0.74rem; }
.bench-table tfoot th, .bench-table tfoot td { padding: 0.5rem 0.74rem; }
.bench-table td { white-space: nowrap; font-variant-numeric: tabular-nums; }
.bench-table tfoot td[colspan] { white-space: normal; }
.bench-ratio { display: inline-block; min-width: 3.4rem; font-family: var(--font-mono); font-size: 0.8rem; font-weight: 600; }
.bench-ratio-inline { font-family: var(--font-mono); font-size: 0.79rem; font-weight: 600; }
.bench-ratio.win, .bench-ratio-inline.win { color: var(--req); }
.bench-ratio.tie, .bench-ratio-inline.tie { color: var(--accent); }
.bench-ratio.slow, .bench-ratio-inline.slow { color: var(--danger); }
.bench-bar { display: inline-block; vertical-align: middle; width: 120px; height: 7px; border-radius: 99px; background: var(--bg-alt); border: 1px solid var(--border); overflow: hidden; margin-left: 0.45rem; }
.bench-bar-fill { display: block; height: 100%; border-radius: 99px; }
.bench-bar-fill.win { background: var(--req); }
.bench-bar-fill.tie { background: var(--accent); }
.bench-bar-fill.slow { background: var(--danger); }
.status-pill { display: inline-block; font-family: var(--font-mono); font-size: 0.72rem; padding: 0.12rem 0.5rem; border-radius: 3px; border: 1px solid var(--border); background: var(--bg-alt); color: var(--fg-muted); }
.status-pill.ok { border-color: rgba(21, 128, 61, 0.35); background: rgba(21, 128, 61, 0.12); color: var(--req); }
.status-pill.active { border-color: rgba(234, 179, 103, 0.45); background: var(--accent-soft); color: var(--accent); }
.rm-timeline { position: relative; display: flex; flex-direction: column; margin: 1.5rem 0 1.4rem; padding: 0; list-style: none; }
.rm-step { position: relative; display: grid; grid-template-columns: 32px minmax(0, 1fr); gap: 1.1rem; padding-bottom: 1.5rem; }
.rm-step:last-child { padding-bottom: 0; }
.rm-rail { position: relative; display: flex; flex-direction: column; align-items: center; }
.rm-rail::after { content: ""; position: absolute; top: 24px; bottom: -14px; left: 50%; width: 2px; transform: translateX(-50%); background: var(--border-strong); }
.rm-step:last-child .rm-rail::after { display: none; }
.rm-step.is-done .rm-rail::after { background: var(--req); opacity: 0.5; }
.rm-step.is-active .rm-rail::after { background: linear-gradient(180deg, var(--accent), var(--border-strong)); }
.rm-node { position: relative; z-index: 2; width: 13px; height: 13px; margin-top: 0.95rem; transform: rotate(45deg); border-radius: 2px; border: 2px solid var(--border-strong); background: var(--bg); flex-shrink: 0; }
.rm-step.is-done .rm-node { border-color: var(--req); background: var(--req); box-shadow: 0 0 0 4px rgba(74, 222, 128, 0.14); }
.rm-step.is-active .rm-node { border-color: var(--accent); background: var(--accent); box-shadow: 0 0 0 5px var(--accent-soft); }
.rm-card { padding: 1.15rem 1.35rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-card); }
.rm-step.is-done .rm-card { border-color: rgba(74, 222, 128, 0.24); }
.rm-step.is-active .rm-card { border-color: rgba(234, 179, 103, 0.42); }
.rm-head { display: flex; flex-wrap: wrap; align-items: center; gap: 0.5rem 0.75rem; margin-bottom: 0.45rem; }
.rm-stage { font-family: var(--font-mono); font-size: 0.72rem; font-weight: 600; letter-spacing: 0.08em; text-transform: uppercase; color: var(--fg-muted); }
.rm-card h3 { margin: 0 0 0.45rem; font-family: var(--font-display); font-size: 1.28rem; font-weight: 400; letter-spacing: -0.025em; color: var(--fg); line-height: 1.2; }
.rm-card p { margin: 0; font-size: 0.91rem; line-height: 1.58; color: var(--fg-muted); }
.rm-chips { display: flex; flex-wrap: wrap; gap: 0.4rem; list-style: none; margin: 0.8rem 0 0; padding: 0; }
.rm-chips li { font-family: var(--font-mono); font-size: 0.72rem; padding: 0.16rem 0.52rem; border: 1px solid var(--border); border-radius: 3px; background: var(--bg-alt); color: var(--fg-muted); }
.rm-license-bar { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 0.5rem 1.25rem; padding: 0.85rem 1.15rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--bg-alt); font-size: 0.86rem; color: var(--fg-muted); }
.rm-license-bar strong { color: var(--fg); }
.site-footer { border-top: 1px solid var(--border); background: var(--bg-alt); margin-top: 3rem; }
.footer-inner { max-width: 1560px; margin: 0 auto; padding: 2.5rem clamp(1.25rem, 3.5vw, 3.5rem); display: flex; align-items: flex-start; justify-content: space-between; gap: 2.5rem; flex-wrap: wrap; }
.footer-brand { max-width: 34ch; }
.footer-logo { font-family: var(--font-display); font-size: 1.32rem; font-weight: 400; letter-spacing: -0.03em; color: var(--fg); text-decoration: none; }
.footer-logo:hover { color: var(--accent); text-decoration: none; }
.footer-copy { margin: 0.45rem 0 0; font-size: 0.84rem; line-height: 1.55; color: var(--fg-muted); }
.footer-links { display: flex; flex-wrap: wrap; gap: 1.75rem 3.25rem; }
.footer-col { display: flex; flex-direction: column; gap: 0.42rem; min-width: 112px; }
.footer-col-title { font-family: var(--font-mono); font-size: 0.7rem; font-weight: 600; letter-spacing: 0.12em; text-transform: uppercase; color: var(--fg-dim); margin-bottom: 0.2rem; }
.footer-col a { font-size: 0.86rem; color: var(--fg-muted); text-decoration: none; transition: color 0.14s ease; }
.footer-col a:hover { color: var(--accent); text-decoration: none; }
@media (max-width: 1120px) {
  .book-list, .guide-list, .mod-list { grid-template-columns: 1fr; gap: 1.25rem; }
  .band-rail { position: static; }
  .home-pillars { grid-template-columns: repeat(2, minmax(0, 1fr)); row-gap: 2rem; }
  .pillar { padding: 0.35rem 1.25rem; }
  .pillar:nth-child(odd) { padding-left: 0; }
  .pillar:nth-child(odd)::before { display: none; }
  .mast-nav { gap: 1.15rem; font-size: 0.86rem; }
  .site-page-wide .site-card-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); }
}
@media (max-width: 960px) {
  .pipe-rail { grid-template-columns: 1fr; gap: 0.35rem; padding: 0.85rem; }
  .pipe-spine { display: none; }
  .pipe-node { flex-direction: row; justify-content: flex-start; gap: 0.7rem; text-align: left; padding: 0.5rem 0.7rem; }
  .pipe-num, .pipe-dot { margin-bottom: 0; }
  .pipe-sub { margin-top: 0; margin-left: auto; }
  .pipe-detail { grid-template-columns: 1fr; height: auto; }
  .pipe-spec { border-right: 0; border-bottom: 1px solid var(--border); overflow-y: visible; }
  .pipe-view { max-height: 360px; }
  .site-card-grid, .site-page-wide .site-card-grid { grid-template-columns: 1fr; }
}
@media (max-width: 900px) {
  :root { --mast-h: 62px; }
  .mast-inner { grid-template-columns: auto 1fr auto; gap: 0.75rem; }
  .mast-name { font-size: 1.28rem; }
  .mast-nav { gap: 1rem; font-size: 0.86rem; }
  .cmd-trigger span { display: none; }
  .layout { grid-template-columns: 1fr; }
  .sidebar { position: static; height: auto; border-right: none; border-bottom: 1px solid var(--border); }
  .content { padding: 1.5rem 1.2rem 3rem; }
  .content.landing { padding: 0 0 3rem; }
  .chapter-ledger { grid-template-columns: 1fr; }
  .home-pillars { grid-template-columns: 1fr; }
  .pillar { padding: 0.5rem 0; }
  .pillar + .pillar::before { display: none; }
  .play-workspace { grid-template-columns: 1fr; }
  .chapter-pager { grid-template-columns: 1fr; }
  .search-keys { display: none; }
}
)";
}

pub(module) const fn search_js() str<'static> {
    return M"((function () {
  var root = document.body.getAttribute('data-root') || '';
  var index = null;
  var loading = false;
  var pending = [];

  function flush(data) {
    index = Array.isArray(data) ? data : [];
    var q = pending;
    pending = [];
    for (var i = 0; i < q.length; i++) q[i](index);
  }

  function loadIndex(cb) {
    if (index !== null) { cb(index); return; }
    if (Array.isArray(window.__SC_SEARCH_INDEX__)) {
      index = window.__SC_SEARCH_INDEX__;
      cb(index);
      return;
    }
    pending.push(cb);
    if (loading) return;
    loading = true;
    var s = document.createElement('script');
    s.src = root + 'search-index.js';
    s.onload = function () {
      if (Array.isArray(window.__SC_SEARCH_INDEX__)) {
        flush(window.__SC_SEARCH_INDEX__);
      } else {
        flush([]);
      }
    };
    s.onerror = function () {
      fetch(root + 'search-index.json').then(function (r) { return r.json(); }).then(function (data) {
        flush(data);
      }).catch(function () { flush([]); });
    };
    (document.head || document.body).appendChild(s);
  }

  function score(entry, q) {
    var n = (entry.short || '').toLowerCase();
    var f = (entry.name || '').toLowerCase();
    var s = (entry.summary || '').toLowerCase();
    if (n === q || f === q) return 1000;
    if (n.indexOf(q) === 0) return 800 - n.length;
    if (f.indexOf(q) === 0) return 700 - f.length;
    var ni = n.indexOf(q);
    if (ni >= 0) return 500 - ni;
    var fi = f.indexOf(q);
    if (fi >= 0) return 400 - fi;
    var qi = 0;
    for (var i = 0; i < f.length && qi < q.length; i++) {
      if (f[i] === q[qi]) qi++;
    }
    if (qi === q.length) return 250 - f.length;
    if (s.indexOf(q) >= 0) return 100;
    return 0;
  }

  function kindOrder(k) {
    if (k === 'guide') return 0;
    if (k === 'module') return 1;
    if (k === 'interface') return 2;
    if (k === 'struct' || k === 'enum' || k === 'union' || k === 'type') return 3;
    if (k === 'fn') return 4;
    if (k === 'const' || k === 'static') return 5;
    if (k === 'method') return 6;
    return 7;
  }

  function pathDepth(name) {
    if (!name) return 99;
    var n = 0;
    var idx = -1;
    while ((idx = name.indexOf('::', idx + 2)) >= 0) n++;
    return n;
  }

  function isStdEntry(e) {
    var nm = e.name || '';
    return nm === 'std' || nm.indexOf('std::') === 0;
  }

  function browseCmp(a, b) {
    var ka = kindOrder(a.e.kind);
    var kb = kindOrder(b.e.kind);
    if (ka !== kb) return ka - kb;
    if (a.e.kind === 'guide') return a.i - b.i;
    var sa = isStdEntry(a.e) ? 0 : 1;
    var sb = isStdEntry(b.e) ? 0 : 1;
    if (sa !== sb) return sa - sb;
    var da = pathDepth(a.e.name);
    var db = pathDepth(b.e.name);
    if (da !== db) return da - db;
    var na = (a.e.name || '').toLowerCase();
    var nb = (b.e.name || '').toLowerCase();
    if (na < nb) return -1;
    if (na > nb) return 1;
    return a.i - b.i;
  }

  function queryIndex(data, q, kind, limit) {
    var hits = [];
    for (var i = 0; i < data.length; i++) {
      var e = data[i];
      if (kind && e.kind !== kind) continue;
      if (!q) {
        hits.push({ sc: 1, i: i, e: e });
      } else {
        var sc = score(e, q);
        if (sc > 0) hits.push({ sc: sc, i: i, e: e });
      }
    }
    if (!q) {
      hits.sort(browseCmp);
    } else {
      hits.sort(function (a, b) { return b.sc - a.sc || (a.e.name < b.e.name ? -1 : 1); });
    }
    var out = [];
    for (var k = 0; k < hits.length && k < limit; k++) out.push(hits[k].e);
    return out;
  }

  function kindShort(kind) {
    if (kind === 'interface') return 'iface';
    if (kind === 'method') return 'meth';
    if (kind === 'module') return 'mod';
    return kind || 'item';
  }

  function appendHighlighted(el, text, q) {
    if (!q) {
      el.textContent = text;
      return;
    }
    var low = text.toLowerCase();
    var idx = low.indexOf(q);
    if (idx < 0) {
      el.textContent = text;
      return;
    }
    if (idx > 0) el.appendChild(document.createTextNode(text.slice(0, idx)));
    var mk = document.createElement('mark');
    mk.textContent = text.slice(idx, idx + q.length);
    el.appendChild(mk);
    if (idx + q.length < text.length) el.appendChild(document.createTextNode(text.slice(idx + q.length)));
  }

  function makeHitLink(e, q) {
    var a = document.createElement('a');
    a.className = 'search-hit';
    a.href = root + e.url;
    var top = document.createElement('div');
    top.className = 'hit-row';
    var badge = document.createElement('span');
    badge.className = 'hit-kind hit-kind-' + (e.kind || 'item');
    badge.textContent = kindShort(e.kind);
    top.appendChild(badge);
    var nameEl = document.createElement('span');
    nameEl.className = 'hit-name';
    appendHighlighted(nameEl, e.name || '', q || '');
    top.appendChild(nameEl);
    var go = document.createElement('span');
    go.className = 'hit-go';
    go.setAttribute('aria-hidden', 'true');
    go.textContent = '\u21b5';
    top.appendChild(go);
    a.appendChild(top);
    if (e.sig) {
      var sig = document.createElement('div');
      sig.className = 'hit-sig';
      sig.textContent = e.sig;
      a.appendChild(sig);
    }
    if (e.summary) {
      var meta = document.createElement('div');
      meta.className = 'search-hit-meta';
      meta.textContent = e.summary;
      a.appendChild(meta);
    }
    return a;
  }

  var activePageInput = null;
  var activeDrawer = null;
  var activeDrawerBackdrop = null;
  var activeLspObserver = null;
  var prewarmTriggered = false;
  var cachedHostKey = null;
  var hostKeyResolved = false;

  function initChromeAndSearch() {
  // Theme toggle.
  var themeBtn = document.getElementById('theme-toggle');
  if (themeBtn) {
    themeBtn.addEventListener('click', function () {
      var cur = document.documentElement.getAttribute('data-theme');
      if (!cur) {
        cur = window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';
      }
      var next = cur === 'dark' ? 'light' : 'dark';
      document.documentElement.setAttribute('data-theme', next);
      try { localStorage.setItem('sc_theme', next); } catch (_) {}
    });
  }

  var cmdOpenBtn = document.getElementById('cmd-open');
  if (cmdOpenBtn) cmdOpenBtn.addEventListener('click', openCmd);

  // Sidebar quick filter.
  var input = document.getElementById('doc-search');
  var panel = document.getElementById('search-results');
  if (input && panel) {
    input.addEventListener('input', function () {
      var q = input.value.trim().toLowerCase();
      if (!q) { panel.hidden = true; panel.textContent = ''; return; }
      loadIndex(function (data) {
        var items = queryIndex(data, q, '', 25);
        panel.textContent = '';
        if (items.length === 0) { panel.hidden = true; return; }
        for (var i = 0; i < items.length; i++) panel.appendChild(makeHitLink(items[i], q));
        panel.hidden = false;
      });
    });
  }

  // Dedicated search.html controller.
  var pageInput = document.getElementById('page-search-input');
  activePageInput = pageInput;
  var pageClear = document.getElementById('page-search-clear');
  var pageResults = document.getElementById('page-search-results');
  var pageMeta = document.getElementById('page-search-meta');
  var kindBox = document.getElementById('page-search-kinds');
  if (pageInput && pageResults) {
    var activeKind = '';
    var pageSel = -1;
    function updatePageSelection() {
      var links = pageResults.querySelectorAll('.search-hit');
      for (var i = 0; i < links.length; i++) {
        var on = i === pageSel;
        links[i].classList.toggle('selected', on);
        if (on && links[i].scrollIntoView) links[i].scrollIntoView({ block: 'nearest' });
      }
    }
    function renderPageSearch() {
      var raw = pageInput.value;
      var q = raw.trim().toLowerCase();
      if (pageClear) pageClear.hidden = raw.length === 0;
      loadIndex(function (data) {
        var counts = { '': 0 };
        for (var ci = 0; ci < data.length; ci++) {
          var ce = data[ci];
          if (!q || score(ce, q) > 0) {
            counts['']++;
            counts[ce.kind] = (counts[ce.kind] || 0) + 1;
          }
        }
        if (kindBox) {
          var kbtns = kindBox.querySelectorAll('.kind-pill');
          for (var kb = 0; kb < kbtns.length; kb++) {
            var kk = kbtns[kb].getAttribute('data-kind') || '';
            var kc = kbtns[kb].querySelector('.kind-count');
            if (kc) kc.textContent = String(counts[kk] || 0);
          }
        }
        pageResults.textContent = '';
        if (!q && !activeKind && data.length > 0) {
          var groups = [
            { title: 'The Book & Guides', kinds: ['guide'], jumpKind: 'guide', limit: 8 },
            { title: 'Modules', kinds: ['module'], jumpKind: 'module', limit: 10 },
            { title: 'Types & Interfaces', kinds: ['struct', 'enum', 'interface', 'type'], jumpKind: 'struct', limit: 10 },
            { title: 'Functions', kinds: ['fn'], jumpKind: 'fn', limit: 10 }
          ];
          var shownCount = 0;
          for (var gi = 0; gi < groups.length; gi++) {
            var grp = groups[gi];
            var ghits = [];
            for (var di = 0; di < data.length; di++) {
              if (grp.kinds.indexOf(data[di].kind) >= 0) ghits.push({ sc: 1, i: di, e: data[di] });
            }
            if (ghits.length === 0) continue;
            ghits.sort(browseCmp);
            var ghead = document.createElement('div');
            ghead.className = 'search-group-head';
            var gtitle = document.createElement('span');
            gtitle.className = 'search-group-title';
            gtitle.textContent = grp.title;
            ghead.appendChild(gtitle);
            if (ghits.length > grp.limit) {
              var gmore = document.createElement('button');
              gmore.type = 'button';
              gmore.className = 'search-group-more';
              gmore.textContent = 'View all ' + ghits.length + ' \u2192';
              (function (targetKind) {
                gmore.addEventListener('click', function () {
                  activeKind = targetKind;
                  if (kindBox) {
                    var btns = kindBox.querySelectorAll('.kind-pill');
                    for (var bi = 0; bi < btns.length; bi++) {
                      btns[bi].classList.toggle('active', (btns[bi].getAttribute('data-kind') || '') === targetKind);
                    }
                  }
                  renderPageSearch();
                });
              })(grp.jumpKind);
              ghead.appendChild(gmore);
            }
            pageResults.appendChild(ghead);
            for (var ri = 0; ri < ghits.length && ri < grp.limit; ri++) {
              pageResults.appendChild(makeHitLink(ghits[ri].e, ''));
              shownCount++;
            }
          }
          pageSel = shownCount > 0 ? 0 : -1;
          if (shownCount === 0) {
            var empty0 = document.createElement('div');
            empty0.className = 'search-empty';
            empty0.textContent = 'No indexed symbols found.';
            pageResults.appendChild(empty0);
          } else {
            updatePageSelection();
          }
          if (pageMeta) {
            pageMeta.textContent = 'Browsing ' + data.length + ' indexed entries';
          }
          return;
        }
        var items = queryIndex(data, q, activeKind, 100);
        pageSel = items.length > 0 ? 0 : -1;
        if (items.length === 0) {
          var empty = document.createElement('div');
          empty.className = 'search-empty';
          empty.textContent = q ? 'No matches for "' + raw.trim() + '". Try a shorter prefix or another kind filter.' : 'No indexed symbols found.';
          pageResults.appendChild(empty);
        } else {
          for (var i = 0; i < items.length; i++) pageResults.appendChild(makeHitLink(items[i], q));
          updatePageSelection();
        }
        if (pageMeta) {
          var total = counts[activeKind] || 0;
          var shown = items.length < total ? items.length + ' of ' + total : String(total);
          pageMeta.textContent = shown + (total === 1 ? ' match' : ' matches') + (q ? ' for "' + raw.trim() + '"' : '');
        }
      });
    }
    pageInput.addEventListener('input', renderPageSearch);
    pageInput.addEventListener('keydown', function (ev) {
      var links = pageResults.querySelectorAll('.search-hit');
      if (ev.key === 'Escape') {
        if (pageInput.value) {
          ev.preventDefault();
          pageInput.value = '';
          renderPageSearch();
        }
      } else if (ev.key === 'ArrowDown' && links.length > 0) {
        ev.preventDefault();
        pageSel = (pageSel + 1) % links.length;
        updatePageSelection();
      } else if (ev.key === 'ArrowUp' && links.length > 0) {
        ev.preventDefault();
        pageSel = (pageSel - 1 + links.length) % links.length;
        updatePageSelection();
      } else if (ev.key === 'Enter' && links.length > 0 && pageSel >= 0) {
        ev.preventDefault();
        navigateTo(links[pageSel].href);
      }
    });
    if (pageClear) {
      pageClear.addEventListener('click', function () {
        pageInput.value = '';
        pageInput.focus();
        renderPageSearch();
      });
    }
    if (kindBox) {
      var pills = kindBox.querySelectorAll('.kind-pill');
      for (var p = 0; p < pills.length; p++) {
        pills[p].addEventListener('click', function () {
          activeKind = this.getAttribute('data-kind') || '';
          for (var j = 0; j < pills.length; j++) pills[j].classList.toggle('active', pills[j] === this);
          renderPageSearch();
        });
      }
    }
    var params = new URLSearchParams(window.location.search || '');
    if (params.get('q')) pageInput.value = params.get('q');
    renderPageSearch();
  }

  // Expand all / Collapse all tree buttons.
  var treeBtns = document.querySelectorAll('.tree-act-btn[data-tree-toggle]');
  for (var tb = 0; tb < treeBtns.length; tb++) {
    treeBtns[tb].addEventListener('click', function () {
      var sel = this.getAttribute('data-tree-target');
      var open = this.getAttribute('data-tree-toggle') === 'open';
      var scope = sel ? document.querySelector(sel) : document;
      if (!scope) return;
      var tdirs = scope.querySelectorAll('details');
      for (var d = 0; d < tdirs.length; d++) tdirs[d].open = open;
    });
  }
  }

  // Global Quick Search (/).
  var cmdBackdrop = document.createElement('div');
  cmdBackdrop.className = 'cmd-backdrop';
  cmdBackdrop.hidden = true;
  cmdBackdrop.innerHTML = '<div class="cmd-modal" role="dialog" aria-modal="true" aria-label="Search documentation"><div class="cmd-input-row"><svg viewBox="0 0 16 16" width="15" height="15" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true"><circle cx="7" cy="7" r="4.5"/><path d="M10.5 10.5L14 14" stroke-linecap="round"/></svg><input id="cmd-input" type="search" placeholder="Jump to guide, module, or symbol..." autocomplete="off"><kbd>Esc</kbd></div><div id="cmd-list" class="cmd-list"></div><div class="cmd-foot"><span><kbd>&uarr;</kbd><kbd>&darr;</kbd> navigate &middot; <kbd>&crarr;</kbd> open</span><span>Super-C Index</span></div></div>';
  document.body.appendChild(cmdBackdrop);
  var cmdInput = document.getElementById('cmd-input');
  var cmdList = document.getElementById('cmd-list');
  var cmdSel = 0;

  function updateCmdSelection() {
    var links = cmdList.querySelectorAll('.search-hit');
    for (var i = 0; i < links.length; i++) {
      var on = i === cmdSel;
      links[i].classList.toggle('selected', on);
      if (on && links[i].scrollIntoView) links[i].scrollIntoView({ block: 'nearest' });
    }
  }

  function renderCmd() {
    var q = cmdInput.value.trim().toLowerCase();
    loadIndex(function (data) {
      var items = queryIndex(data, q, '', 20);
      cmdList.textContent = '';
      cmdSel = 0;
      if (items.length === 0) {
        var emp = document.createElement('div');
        emp.className = 'cmd-empty';
        emp.textContent = 'No matching symbols or guides.';
        cmdList.appendChild(emp);
        return;
      }
      for (var i = 0; i < items.length; i++) cmdList.appendChild(makeHitLink(items[i], q));
      updateCmdSelection();
    });
  }

  function openCmd() {
    cmdBackdrop.hidden = false;
    cmdInput.value = '';
    cmdInput.focus();
    renderCmd();
  }

  function closeCmd() {
    cmdBackdrop.hidden = true;
  }

  cmdBackdrop.addEventListener('click', function (ev) {
    if (ev.target === cmdBackdrop) closeCmd();
  });
  cmdInput.addEventListener('input', renderCmd);
  cmdInput.addEventListener('keydown', function (ev) {
    var links = cmdList.querySelectorAll('.search-hit');
    if (ev.key === 'Escape') {
      closeCmd();
    } else if (ev.key === 'ArrowDown' && links.length > 0) {
      ev.preventDefault();
      cmdSel = (cmdSel + 1) % links.length;
      updateCmdSelection();
    } else if (ev.key === 'ArrowUp' && links.length > 0) {
      ev.preventDefault();
      cmdSel = (cmdSel - 1 + links.length) % links.length;
      updateCmdSelection();
    } else if (ev.key === 'Enter' && links.length > 0) {
      ev.preventDefault();
      closeCmd();
      navigateTo(links[cmdSel].href);
    }
  });

  document.addEventListener('keydown', function (ev) {
    var active = document.activeElement;
    var tag = active ? active.tagName : '';
    var typing = tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || !!(active && active.isContentEditable);
    if (ev.key === '/' && !typing && cmdBackdrop.hidden && !ev.metaKey && !ev.ctrlKey && !ev.altKey) {
      ev.preventDefault();
      if (activePageInput) {
        activePageInput.focus();
        activePageInput.select();
      } else {
        openCmd();
      }
      return;
    }
    if (ev.key === 'Escape') {
      if (!cmdBackdrop.hidden) {
        closeCmd();
        return;
      }
      if (activeDrawer && activeDrawer.classList.contains('open')) {
        activeDrawer.classList.remove('open');
        if (activeDrawerBackdrop) activeDrawerBackdrop.hidden = true;
        return;
      }
    }
    if (!typing && cmdBackdrop.hidden && !ev.defaultPrevented && !ev.metaKey && !ev.ctrlKey && !ev.altKey && !ev.shiftKey) {
      if (ev.key === 'ArrowLeft') {
        var prevLink = document.querySelector('a.pager-prev[href]');
        if (prevLink) {
          ev.preventDefault();
          navigateTo(prevLink.href);
        }
      } else if (ev.key === 'ArrowRight') {
        var nextLink = document.querySelector('a.pager-next[href]');
        if (nextLink) {
          ev.preventDefault();
          navigateTo(nextLink.href);
        }
      }
    }
  });

  // Shared WebAssembly runner for inline snippet execution, LSP semantic coloring, and pre-warming.
  var isPlayPage = !!document.querySelector('.play-shell');
  var snippetManifestPromise = null;
  var snippetPort = null;
  var snippetReady = false;
  var snippetReadyPromise = null;
  var snippetReadyResolve = null;
  var snippetReadyReject = null;
  var snippetNextId = 1;
  var snippetPending = {};
  var snippetLspPending = {};
  var snippetLspVer = 1;
  var snippetLspQueue = [];
  var snippetLspBusy = false;
  var snippetExecActive = 0;
  var snippetStatusCbs = [];

  var SEM_CLASSES = [
    'tok-ns', 'tok-type', 'tok-enum', 'tok-enum-mem', 'tok-iface', 'tok-tparam',
    'tok-param', 'tok-var', 'tok-prop', 'tok-fn', 'tok-method', 'tok-kw'
  ];
  var KW_SET = {
    'fn': 1, 'pub': 1, 'let': 1, 'mut': 1, 'const': 1, 'static': 1, 'return': 1,
    'if': 1, 'else': 1, 'while': 1, 'for': 1, 'in': 1, 'do': 1, 'loop': 1, 'break': 1,
    'continue': 1, 'switch': 1, 'case': 1, 'struct': 1, 'enum': 1, 'union': 1, 'interface': 1,
    'extend': 1, 'type': 1, 'import': 1, 'as': 1, 'extern': 1, 'unsafe': 1, 'move': 1,
    'dyn': 1, 'where': 1, 'defer': 1, 'requires': 1, 'ensures': 1, 'decreases': 1,
    'invariant': 1, 'panics': 1, 'spec': 1, 'lemma': 1, 'forall': 1, 'exists': 1,
    'old': 1, 'ghost': 1, 'assert': 1, 'self': 1, 'Self': 1, 'launch': 1, 'select': 1,
    'sizeof': 1, 'alignof': 1, 'static_assert': 1, 'inline': 1, 'parallel': 1, 'asm': 1,
    'by': 1, 'is': 1, 'sealed': 1
  };
  var CONST_SET = { 'true': 1, 'false': 1, 'null': 1 };
  var TYPE_SET = {
    'bool': 1, 'char': 1, 'i8': 1, 'i16': 1, 'i32': 1, 'i64': 1, 'isize': 1,
    'u8': 1, 'u16': 1, 'u32': 1, 'u64': 1, 'usize': 1, 'f32': 1, 'f64': 1,
    'c32': 1, 'c64': 1, 'va_list': 1, 'void': 1, 'never': 1, 'str': 1,
    'int': 1, 'nat': 1, 'f32x4': 1, 'f64x2': 1, 'i32x4': 1, 'u8x16': 1
  };
  var TOP_DECL_SET = {
    'pub': 1, 'struct': 1, 'enum': 1, 'union': 1, 'interface': 1, 'extend': 1,
    'type': 1, 'static': 1, 'extern': 1, 'spec': 1, 'lemma': 1, 'sealed': 1
  };

  var COPY_ICON_SVG = '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="5.5" y="5.5" width="8" height="8" rx="1.5"/><path d="M10.5 5.5V3.5A1.5 1.5 0 0 0 9 2H3.5A1.5 1.5 0 0 0 2 3.5V9a1.5 1.5 0 0 0 1.5 1.5h2"/></svg>';
  var CHECK_ICON_SVG = '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 8.5l3.2 3.2L13 4.8"/></svg>';

  function fallbackCopyText(text) {
    try {
      var ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.position = 'fixed';
      ta.style.top = '-9999px';
      ta.style.left = '-9999px';
      ta.style.opacity = '0';
      document.body.appendChild(ta);
      ta.focus();
      ta.select();
      ta.setSelectionRange(0, text.length);
      var ok = false;
      try { ok = !!document.execCommand('copy'); } catch (_) { ok = false; }
      document.body.removeChild(ta);
      return ok;
    } catch (_) {
      return false;
    }
  }

  function copyText(text) {
    var val = String(text == null ? '' : text);
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      return navigator.clipboard.writeText(val).then(function () {
        return true;
      }).catch(function () {
        return fallbackCopyText(val);
      });
    }
    return Promise.resolve(fallbackCopyText(val));
  }

  function escHtml(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }

  function decodeSemTokens(data) {
    var byLine = {};
    if (!data || data.length < 5) return byLine;
    var line = 0;
    var start = 0;
    for (var i = 0; i + 4 < data.length; i += 5) {
      var dl = data[i];
      var ds = data[i + 1];
      var len = data[i + 2];
      var ttype = data[i + 3];
      line += dl;
      start = dl === 0 ? start + ds : ds;
      var cls = SEM_CLASSES[ttype] || '';
      if (cls && len > 0) {
        if (!byLine[line]) byLine[line] = [];
        byLine[line].push({ start: start, end: start + len, cls: cls });
      }
    }
    return byLine;
  }

  function isMtOpen(c) { return c === 40 || c === 91 || c === 123; }
  function isMtClose(c) { return c === 41 || c === 93 || c === 125; }
  function mtCloser(c) { return c === 40 ? 41 : c === 91 ? 93 : c === 123 ? 125 : 0; }

  function tryStartMatchertext(line, i) {
    var n = line.length;
    if (line.charCodeAt(i) !== 77) return null;
    if (i > 0 && /[A-Za-z0-9_]/.test(line.charAt(i - 1))) return null;
    var j = i + 1;
    var dn = 0;
    while (j < n && isMtOpen(line.charCodeAt(j))) { j += 1; dn += 1; }
    for (var k = dn - 1; k >= 0; k--) {
      if (j >= n || line.charCodeAt(j) !== mtCloser(line.charCodeAt(i + 1 + k))) return null;
      j += 1;
    }
    if (j + 1 >= n || line.charCodeAt(j) !== 34) return null;
    var outer = line.charCodeAt(j + 1);
    if (!isMtOpen(outer)) return null;
    return {
      openSeq: line.slice(i + 1, i + 1 + dn),
      closeSeq: line.slice(i + 1 + dn, i + 1 + 2 * dn),
      outer: outer,
      afterOpen: j + 2
    };
  }

  function pushMtDelims(spans, start, count, isOpen, brk) {
    for (var k = 0; k < count; k++) {
      if (isOpen) {
        spans.push({ start: start + k, end: start + k + 1, cls: 'tok-brk-' + (brk.depth % 3) });
        brk.depth += 1;
      } else {
        if (brk.depth > 0) brk.depth -= 1;
        spans.push({ start: start + k, end: start + k + 1, cls: 'tok-brk-' + (brk.depth % 3) });
      }
    }
  }

  function scanMtTemplate(line, i, segStart, mt, spans, brk) {
    var n = line.length;
    var top = mt[mt.length - 1];
    while (i < n) {
      var c = line.charCodeAt(i);
      if (isMtOpen(c)) {
        if (top.openSeq.length > 0 && line.slice(i, i + top.openSeq.length) === top.openSeq) {
          if (i > segStart) spans.push({ start: segStart, end: i, cls: 'tok-str' });
          pushMtDelims(spans, i, top.openSeq.length, true, brk);
          i += top.openSeq.length;
          top.inHole = true;
          top.holeDepth = 0;
          return i;
        }
        top.stack.push(c);
        i += 1;
      } else if (isMtClose(c)) {
        if (top.stack.length === 1) {
          if (c === mtCloser(top.stack[0])) {
            i += 1;
            if (i < n && line.charCodeAt(i) === 34) i += 1;
            spans.push({ start: segStart, end: i, cls: 'tok-str' });
            mt.pop();
            return i;
          }
          i += 1;
        } else {
          top.stack.pop();
          i += 1;
        }
      } else {
        i += 1;
      }
    }
    if (n > segStart) spans.push({ start: segStart, end: n, cls: 'tok-str' });
    return n;
  }

  function lexLineSpans(line, brkState) {
    var spans = [];
    var n = line.length;
    var i = 0;
    var prevWord = '';
    var brk = brkState || { depth: 0 };
    if (!brk.mt) brk.mt = [];
    var isImportLine = /^\s*(?:pub(?:\s*\x28[a-z]+\x29)?\s+)?import\s+/.test(line);
    while (i < n) {
      if (brk.mt.length > 0 && !brk.mt[brk.mt.length - 1].inHole) {
        i = scanMtTemplate(line, i, i, brk.mt, spans, brk);
        prevWord = '';
        continue;
      }
      var ch = line.charCodeAt(i);
      if (ch === 47 && i + 1 < n && line.charCodeAt(i + 1) === 47) {
        spans.push({ start: i, end: n, cls: 'tok-cmt' });
        break;
      }
      // Matchertext raw string and delimiter-chain interpolation: M"(...)", M{}"(...)", M[]"(...)"
      if (ch === 77) {
        var mtStart = tryStartMatchertext(line, i);
        if (mtStart) {
          brk.mt.push({
            openSeq: mtStart.openSeq,
            closeSeq: mtStart.closeSeq,
            stack: [mtStart.outer],
            inHole: false,
            holeDepth: 0
          });
          var segStart = i;
          if (mtStart.openSeq.length > 0) {
            var dn = mtStart.openSeq.length;
            spans.push({ start: i, end: i + 1, cls: 'tok-fn' });
            pushMtDelims(spans, i + 1, dn, true, brk);
            pushMtDelims(spans, i + 1 + dn, dn, false, brk);
            segStart = i + 1 + 2 * dn;
          }
          i = scanMtTemplate(line, mtStart.afterOpen, segStart, brk.mt, spans, brk);
          prevWord = '';
          continue;
        }
      }
      // Byte/raw string prefixes: b"...", b'...', r"..."
      if ((ch === 98 || ch === 114) && (i === 0 || !/[A-Za-z0-9_]/.test(line.charAt(i - 1))) && i + 1 < n) {
        var nextP = line.charCodeAt(i + 1);
        if (nextP === 34) {
          var js = i + 2;
          while (js < n) {
            var cs = line.charCodeAt(js);
            if (ch === 98 && cs === 92 && js + 1 < n) { js += 2; continue; }
            js += 1;
            if (cs === 34) break;
          }
          spans.push({ start: i, end: js, cls: 'tok-str' });
          i = js;
          prevWord = '';
          continue;
        }
        if (ch === 98 && nextP === 39) {
          var jb = i + 2;
          var okByte = false;
          if (jb < n && line.charCodeAt(jb) === 92) {
            jb += 2;
            while (jb < n && jb < i + 7 && line.charCodeAt(jb) !== 39) jb += 1;
            if (jb < n && line.charCodeAt(jb) === 39) { jb += 1; okByte = true; }
          } else if (jb + 1 < n && line.charCodeAt(jb) !== 39 && line.charCodeAt(jb + 1) === 39) {
            jb += 2;
            okByte = true;
          }
          if (okByte) {
            spans.push({ start: i, end: jb, cls: 'tok-str' });
            i = jb;
            prevWord = '';
            continue;
          }
        }
      }
      if (ch === 34) {
        var j = i + 1;
        while (j < n) {
          var c = line.charCodeAt(j);
          if (c === 92 && j + 1 < n) { j += 2; continue; }
          j += 1;
          if (c === 34) break;
        }
        spans.push({ start: i, end: j, cls: 'tok-str' });
        i = j;
        prevWord = '';
        continue;
      }
      if (ch === 39) {
        var jc = i + 1;
        var isChar = false;
        if (jc < n && line.charCodeAt(jc) === 92) {
          jc += 2;
          while (jc < n && jc < i + 6 && line.charCodeAt(jc) !== 39) jc += 1;
          if (jc < n && line.charCodeAt(jc) === 39) { jc += 1; isChar = true; }
        } else if (jc + 1 < n && line.charCodeAt(jc) !== 39 && line.charCodeAt(jc + 1) === 39) {
          jc += 2;
          isChar = true;
        }
        if (isChar) {
          spans.push({ start: i, end: jc, cls: 'tok-str' });
          i = jc;
          prevWord = '';
          continue;
        }
        // Lifetime token ('a, 'static): keep 'static as tok-kw and leave other lifetimes plain.
        var jl = i + 1;
        if (jl < n && /[A-Za-z_]/.test(line.charAt(jl))) {
          while (jl < n && /[A-Za-z0-9_]/.test(line.charAt(jl))) jl += 1;
          if (line.slice(i + 1, jl) === 'static') {
            spans.push({ start: i + 1, end: jl, cls: 'tok-kw' });
          }
          i = jl;
          prevWord = '';
          continue;
        }
        i += 1;
        prevWord = '';
        continue;
      }
      if (ch === 64) {
        var ja = i + 1;
        while (ja < n && /[A-Za-z0-9_.]/.test(line.charAt(ja))) ja += 1;
        if (ja > i + 1) {
          spans.push({ start: i, end: ja, cls: 'tok-attr' });
          i = ja;
          prevWord = '';
          continue;
        }
      }
      if (ch >= 48 && ch <= 57 && (i === 0 || !/[A-Za-z0-9_]/.test(line.charAt(i - 1)))) {
        var jn = i + 1;
        if (ch === 48 && jn < n && (line.charCodeAt(jn) === 120 || line.charCodeAt(jn) === 88)) {
          jn += 1;
          while (jn < n && /[0-9a-fA-F_]/.test(line.charAt(jn))) jn += 1;
        } else if (ch === 48 && jn < n && (line.charCodeAt(jn) === 98 || line.charCodeAt(jn) === 66)) {
          jn += 1;
          while (jn < n && /[01_]/.test(line.charAt(jn))) jn += 1;
        } else {
          while (jn < n && /[0-9_]/.test(line.charAt(jn))) jn += 1;
          if (jn + 1 < n && line.charCodeAt(jn) === 46 && line.charCodeAt(jn + 1) >= 48 && line.charCodeAt(jn + 1) <= 57) {
            jn += 1;
            while (jn < n && /[0-9_]/.test(line.charAt(jn))) jn += 1;
          }
          if (jn < n && (line.charCodeAt(jn) === 101 || line.charCodeAt(jn) === 69)) {
            var je = jn + 1;
            if (je < n && (line.charCodeAt(je) === 43 || line.charCodeAt(je) === 45)) je += 1;
            if (je < n && line.charCodeAt(je) >= 48 && line.charCodeAt(je) <= 57) {
              jn = je;
              while (jn < n && /[0-9_]/.test(line.charAt(jn))) jn += 1;
            }
          }
        }
        while (jn < n && /[a-zA-Z0-9]/.test(line.charAt(jn))) jn += 1;
        spans.push({ start: i, end: jn, cls: 'tok-num' });
        i = jn;
        prevWord = '';
        continue;
      }
      if ((ch >= 65 && ch <= 90) || (ch >= 97 && ch <= 122) || ch === 95) {
        var jw = i + 1;
        while (jw < n && /[A-Za-z0-9_]/.test(line.charAt(jw))) jw += 1;
        var word = line.slice(i, jw);
        var nextNonSpace = jw;
        while (nextNonSpace < n && line.charCodeAt(nextNonSpace) === 32) nextNonSpace += 1;
        var nextCode = nextNonSpace < n ? line.charCodeAt(nextNonSpace) : 0;
        var next2Code = nextNonSpace + 1 < n ? line.charCodeAt(nextNonSpace + 1) : 0;
        var cls = '';
        if (CONST_SET[word]) {
          cls = 'tok-num';
        } else if (KW_SET[word]) {
          cls = 'tok-kw';
        } else if (TYPE_SET[word]) {
          cls = 'tok-builtin-type';
        } else if (prevWord === 'fn' || prevWord === 'lemma' || nextCode === 40) {
          cls = 'tok-fn';
        } else if (prevWord === 'struct' || prevWord === 'enum' || prevWord === 'union' || prevWord === 'interface' || prevWord === 'type' || (word.charCodeAt(0) >= 65 && word.charCodeAt(0) <= 90)) {
          cls = 'tok-type';
        } else if ((nextCode === 58 && next2Code === 58) || isImportLine) {
          cls = 'tok-ns';
        } else if (word !== '_') {
          cls = 'tok-var';
        }
        if (cls) spans.push({ start: i, end: jw, cls: cls });
        prevWord = word;
        i = jw;
        continue;
      }
      if (ch === 40 || ch === 91 || ch === 123) {
        if (brk.mt.length > 0 && brk.mt[brk.mt.length - 1].inHole) {
          brk.mt[brk.mt.length - 1].holeDepth += 1;
        }
        spans.push({ start: i, end: i + 1, cls: 'tok-brk-' + (brk.depth % 3) });
        brk.depth += 1;
        prevWord = '';
        i += 1;
        continue;
      }
      if (ch === 41 || ch === 93 || ch === 125) {
        if (brk.mt.length > 0 && brk.mt[brk.mt.length - 1].inHole) {
          var mtTop = brk.mt[brk.mt.length - 1];
          if (mtTop.holeDepth > 0) {
            mtTop.holeDepth -= 1;
          } else if (mtTop.closeSeq.length > 0 && line.slice(i, i + mtTop.closeSeq.length) === mtTop.closeSeq) {
            pushMtDelims(spans, i, mtTop.closeSeq.length, false, brk);
            mtTop.inHole = false;
            var nextI = i + mtTop.closeSeq.length;
            i = scanMtTemplate(line, nextI, nextI, brk.mt, spans, brk);
            prevWord = '';
            continue;
          }
        }
        if (brk.depth > 0) brk.depth -= 1;
        spans.push({ start: i, end: i + 1, cls: 'tok-brk-' + (brk.depth % 3) });
        prevWord = '';
        i += 1;
        continue;
      }
      if (ch !== 32 && ch !== 9) prevWord = '';
      i += 1;
    }
    return spans;
  }

  function renderCodeLines(text, opts) {
    var o = opts || {};
    var semByLine = o.semByLine || null;
    var diagByLine = o.diagByLine || null;
    var lineSev = o.lineSev || null;
    var hintsByLine = o.hintsByLine || null;
    var lines = String(text || '').split('\n');
    var gHtml = [];
    var out = [];
    var brk = { depth: 0 };
    for (var li = 0; li < lines.length; li++) {
      var gs = lineSev ? lineSev[li] : 0;
      var gcls = gs === 1 ? ' gut-err' : gs === 2 ? ' gut-warn' : '';
      gHtml.push('<div class="gut-line' + gcls + '">' + (li + 1) + '</div>');
      var line = lines[li];
      var len = line.length;
      var hlList = hintsByLine ? hintsByLine[li] : null;
      if (hlList && hlList.length > 1) {
        hlList.sort(function (a, b) { return a.col - b.col; });
      }
      var hintIdx = 0;
      if (len === 0) {
        var emptyBuf = [];
        if (hlList) {
          for (; hintIdx < hlList.length; hintIdx++) {
            emptyBuf.push('<span class="inlay-slot" data-line="' + li + '" data-col="0"><span class="inlay-hint">' + escHtml(hlList[hintIdx].label) + '</span></span>');
          }
        }
        out.push('<div class="ed-line">' + (emptyBuf.length ? emptyBuf.join('') : '&#8203;') + '</div>');
        continue;
      }
      var tokCls = new Array(len);
      var diagSev = diagByLine ? new Array(len) : null;
      var lex = lexLineSpans(line, brk);
      for (var lx = 0; lx < lex.length; lx++) {
        for (var p = lex[lx].start; p < Math.min(lex[lx].end, len); p++) tokCls[p] = lex[lx].cls;
      }
      var sems = semByLine ? semByLine[li] : null;
      if (sems) {
        for (var sx = 0; sx < sems.length; sx++) {
          var ss = Math.max(0, sems[sx].start);
          var se = Math.min(sems[sx].end, len);
          for (var p2 = ss; p2 < se; p2++) {
            if (tokCls[p2] !== 'tok-cmt' && tokCls[p2] !== 'tok-str' && tokCls[p2] !== 'tok-builtin-type') {
              tokCls[p2] = sems[sx].cls;
            }
          }
        }
      }
      var dlist = diagByLine ? diagByLine[li] : null;
      if (dlist && diagSev) {
        for (var dx = 0; dx < dlist.length; dx++) {
          var ds = Math.max(0, Math.min(dlist[dx].start, len - 1));
          var de = Math.max(ds + 1, Math.min(dlist[dx].end, len));
          for (var p3 = ds; p3 < de; p3++) {
            if (!diagSev[p3] || dlist[dx].sev < diagSev[p3]) diagSev[p3] = dlist[dx].sev;
          }
        }
      }
      var lineBuf = [];
      var cur = 0;
      while (cur < len) {
        while (hlList && hintIdx < hlList.length && hlList[hintIdx].col <= cur) {
          var hCol = Math.max(0, Math.min(hlList[hintIdx].col, len));
          lineBuf.push('<span class="inlay-slot" data-line="' + li + '" data-col="' + hCol + '"><span class="inlay-hint">' + escHtml(hlList[hintIdx].label) + '</span></span>');
          hintIdx += 1;
        }
        var nextHintCol = (hlList && hintIdx < hlList.length) ? Math.min(hlList[hintIdx].col, len) : len;
        var tc = tokCls[cur] || '';
        var dv = diagSev ? (diagSev[cur] || 0) : 0;
        var end = cur + 1;
        while (end < nextHintCol && (tokCls[end] || '') === tc && (diagSev ? (diagSev[end] || 0) : 0) === dv) end += 1;
        var seg = escHtml(line.slice(cur, end));
        var clsParts = [];
        if (tc) clsParts.push(tc);
        if (dv === 1) clsParts.push('diag-err');
        else if (dv === 2) clsParts.push('diag-warn');
        else if (dv > 2) clsParts.push('diag-info');
        if (clsParts.length) {
          lineBuf.push('<span class="' + clsParts.join(' ') + '">' + seg + '</span>');
        } else {
          lineBuf.push(seg);
        }
        cur = end;
      }
      while (hlList && hintIdx < hlList.length) {
        var hColEnd = Math.max(0, Math.min(hlList[hintIdx].col, len));
        lineBuf.push('<span class="inlay-slot" data-line="' + li + '" data-col="' + hColEnd + '"><span class="inlay-hint">' + escHtml(hlList[hintIdx].label) + '</span></span>');
        hintIdx += 1;
      }
      out.push('<div class="ed-line">' + lineBuf.join('') + '</div>');
    }
    return { gutterHtml: gHtml.join(''), highlightHtml: out.join(''), lineCount: lines.length };
  }

  function highlightSuperC(code) {
    var lines = String(code || '').replace(/\n$/, '').split('\n');
    var out = [];
    var brk = { depth: 0 };
    for (var i = 0; i < lines.length; i++) {
      var line = lines[i];
      var spans = lexLineSpans(line, brk);
      if (!spans.length) {
        out.push(escHtml(line));
        continue;
      }
      var buf = [];
      var cur = 0;
      for (var j = 0; j < spans.length; j++) {
        var sp = spans[j];
        if (sp.start > cur) buf.push(escHtml(line.slice(cur, sp.start)));
        buf.push('<span class="' + sp.cls + '">' + escHtml(line.slice(sp.start, sp.end)) + '</span>');
        cur = sp.end;
      }
      if (cur < line.length) buf.push(escHtml(line.slice(cur)));
      out.push(buf.join(''));
    }
    return out.join('\n');
  }

  window.__SC_CODE__ = {
    SEM_CLASSES: SEM_CLASSES,
    KW_SET: KW_SET,
    CONST_SET: CONST_SET,
    TYPE_SET: TYPE_SET,
    COPY_ICON_SVG: COPY_ICON_SVG,
    CHECK_ICON_SVG: CHECK_ICON_SVG,
    escHtml: escHtml,
    decodeSemTokens: decodeSemTokens,
    lexLineSpans: lexLineSpans,
    renderCodeLines: renderCodeLines,
    highlightSuperC: highlightSuperC,
    copyText: copyText
  };

  function snippetHasTopDecl(src) {
    var lines = src.split('\n');
    for (var i = 0; i < lines.length; i++) {
      var t = lines[i].trim();
      if (!t || t.indexOf('//') === 0 || /^import\s+/.test(t)) continue;
      if (t.charCodeAt(0) === 64) return true;
      var m = /^([A-Za-z_][A-Za-z0-9_]*)/.exec(t);
      if (!m) return false;
      var kw = m[1];
      if (TOP_DECL_SET[kw]) return true;
      if (kw === 'fn') return /^fn\s+[A-Za-z_]/.test(t);
      if (kw === 'const' || kw === 'ghost') return /^(?:const|ghost)\s+fn\b/.test(t);
      if (kw === 'unsafe') return /^unsafe\s+(?:fn|extern|interface|extend)\b/.test(t);
      return false;
    }
    return false;
  }

  function buildLspJob(pre, rawVisible) {
    var b64 = pre.getAttribute('data-code-b64');
    var fullSrc = b64 ? decodeBase64Utf8(b64) : null;
    if (fullSrc === null) fullSrc = rawVisible;
    var visLines = rawVisible.split('\n');
    var fullLines = fullSrc.split('\n');
    var fullToVis = {};
    var vi = 0;
    for (var fi = 0; fi < fullLines.length && vi < visLines.length; fi++) {
      if (fullLines[fi] === visLines[vi]) {
        fullToVis[fi] = vi;
        vi += 1;
      }
    }
    if (fullSrc.indexOf('fn main' + String.fromCharCode(40)) >= 0 || snippetHasTopDecl(fullSrc)) {
      var directMap = {};
      for (var fk in fullToVis) {
        if (Object.prototype.hasOwnProperty.call(fullToVis, fk)) {
          directMap[fk] = { vis: fullToVis[fk], colShift: 0 };
        }
      }
      return { code: fullSrc, lineMap: directMap };
    }
    var imps = [];
    var impVis = [];
    var body = [];
    var bodyVis = [];
    for (var li = 0; li < fullLines.length; li++) {
      var ln = fullLines[li];
      var mappedV = Object.prototype.hasOwnProperty.call(fullToVis, li) ? fullToVis[li] : -1;
      if (body.length === 0 && /^\s*import\s+/.test(ln)) {
        imps.push(ln);
        impVis.push(mappedV);
      } else {
        body.push(ln);
        bodyVis.push(mappedV);
      }
    }
    var outLines = [];
    var wrapMap = {};
    for (var ii = 0; ii < imps.length; ii++) {
      if (impVis[ii] >= 0) wrapMap[outLines.length] = { vis: impVis[ii], colShift: 0 };
      outLines.push(imps[ii]);
    }
    if (imps.length) outLines.push('');
    outLines.push('pub fn main() i32 ' + String.fromCharCode(123));
    for (var bi = 0; bi < body.length; bi++) {
      if (bodyVis[bi] >= 0) wrapMap[outLines.length] = { vis: bodyVis[bi], colShift: 4 };
      outLines.push('    ' + body[bi]);
    }
    outLines.push('    return 0;');
    outLines.push(String.fromCharCode(125));
    return { code: outLines.join('\n') + '\n', lineMap: wrapMap };
  }

  function pumpLspQueue() {
    if (snippetLspBusy || snippetExecActive > 0 || !snippetPort || !snippetReady || snippetLspQueue.length === 0) return;
    var item = snippetLspQueue.shift();
    if (!item || item.done) {
      pumpLspQueue();
      return;
    }
    snippetLspBusy = true;
    var id = 's_' + (snippetNextId++);
    var ver = snippetLspVer++;
    snippetLspPending[id] = function (msg) {
      snippetLspBusy = false;
      item.done = true;
      if (msg && Array.isArray(msg.semanticTokens) && msg.semanticTokens.length >= 5) {
        var rawSem = decodeSemTokens(msg.semanticTokens);
        var mapped = {};
        for (var lkey in rawSem) {
          if (!Object.prototype.hasOwnProperty.call(rawSem, lkey)) continue;
          var info = item.job.lineMap[lkey];
          if (!info) continue;
          var arr = rawSem[lkey];
          var dst = mapped[info.vis] || (mapped[info.vis] = []);
          for (var si = 0; si < arr.length; si++) {
            var s0 = arr[si].start - info.colShift;
            var e0 = arr[si].end - info.colShift;
            if (e0 > 0) dst.push({ start: Math.max(0, s0), end: e0, cls: arr[si].cls });
          }
        }
        item.highlightEl.innerHTML = renderCodeLines(item.displayText, { semByLine: mapped }).highlightHtml;
      }
      setTimeout(pumpLspQueue, 0);
    };
    snippetPort.postMessage({
      type: 'lsp-sync',
      id: id,
      version: ver,
      code: item.job.code,
      wantTokens: true,
      wantHints: false
    });
  }

  var keepAlivePorts = {};
  var fallbackWorkers = {};

  function resolveAbsUrl(relOrAbs) {
    try { return new URL(relOrAbs, window.location.href).href; } catch (_) { return relOrAbs; }
  }

  function acquireWorker(wurl, onMsg) {
    var absUrl = resolveAbsUrl(wurl);
    var preferDedicated = typeof window !== 'undefined' && window.crossOriginIsolated;
    try {
      if (!preferDedicated && typeof SharedWorker === 'function') {
        if (!keepAlivePorts[absUrl]) {
          var ka = new SharedWorker(absUrl);
          ka.port.start();
          keepAlivePorts[absUrl] = ka.port;
        }
        var sw = new SharedWorker(absUrl);
        sw.port.start();
        sw.port.onmessage = onMsg;
        return {
          postMessage: function (m, t) {
            if (t && t.length) sw.port.postMessage(m, t);
            else sw.port.postMessage(m);
          },
          release: function () {
            sw.port.onmessage = null;
            try { sw.port.close(); } catch (_) {}
          }
        };
      }
    } catch (_) {}
    var entry = fallbackWorkers[absUrl];
    if (!entry) {
      var w = new Worker(absUrl);
      entry = { worker: w, listeners: [] };
      w.onmessage = function (ev) {
        var list = entry.listeners.slice();
        for (var i = 0; i < list.length; i++) {
          try { list[i](ev); } catch (_) {}
        }
      };
      fallbackWorkers[absUrl] = entry;
    }
    entry.listeners.push(onMsg);
    return {
      postMessage: function (m, t) {
        if (t && t.length) entry.worker.postMessage(m, t);
        else entry.worker.postMessage(m);
      },
      release: function () {
        var idx = entry.listeners.indexOf(onMsg);
        if (idx >= 0) entry.listeners.splice(idx, 1);
      }
    };
  }
  window.__SC_CODE__.acquireWorker = acquireWorker;

  function fetchPlayManifest() {
    if (!snippetManifestPromise) {
      var manUrl = resolveAbsUrl(root + 'play/manifest.json');
      snippetManifestPromise = fetch(manUrl, { cache: 'no-cache' }).then(function (r) {
        return r.ok ? r.json() : null;
      }).catch(function () { return null; });
    }
    return snippetManifestPromise;
  }

  function failAllSnippetPending(err) {
    var keys = Object.keys(snippetPending);
    for (var k = 0; k < keys.length; k++) {
      var cb = snippetPending[keys[k]];
      delete snippetPending[keys[k]];
      if (cb && cb.onError) cb.onError(err);
    }
    snippetLspPending = {};
    snippetLspBusy = false;
  }

  function connectSnippetPort(wurl) {
    if (snippetPort) return snippetPort;
    var port = acquireWorker(wurl, function (ev) {
      var msg = ev.data || {};
      if (msg.type === 'ready' || msg.type === 'prewarmed') {
        snippetReady = true;
        var resFn = snippetReadyResolve;
        snippetReadyResolve = null;
        snippetReadyReject = null;
        if (resFn) resFn(port);
        pumpLspQueue();
      } else if (msg.type === 'not-bundled') {
        var errNb = new Error('not-bundled');
        var rejNb = snippetReadyReject;
        snippetReadyPromise = null;
        snippetReadyResolve = null;
        snippetReadyReject = null;
        if (rejNb) rejNb(errNb);
        failAllSnippetPending(errNb);
      } else if (msg.type === 'status') {
        var txt = msg.text || 'Loading WebAssembly compiler...';
        for (var si = 0; si < snippetStatusCbs.length; si++) {
          try { snippetStatusCbs[si](txt); } catch (_) {}
        }
      } else if (msg.type === 'lsp-sync') {
        var lcb = snippetLspPending[msg.id];
        if (lcb) {
          delete snippetLspPending[msg.id];
          lcb(msg);
        }
      } else if (msg.type === 'result') {
        var cb = snippetPending[msg.id];
        if (cb) {
          delete snippetPending[msg.id];
          cb.onResult(msg);
        }
      } else if (msg.type === 'error') {
        var err = new Error(msg.error || 'Compiler error');
        if (msg.id && snippetPending[msg.id]) {
          var ecb = snippetPending[msg.id];
          delete snippetPending[msg.id];
          ecb.onError(err);
        } else if (msg.id && snippetLspPending[msg.id]) {
          var lecb = snippetLspPending[msg.id];
          delete snippetLspPending[msg.id];
          lecb(null);
        } else if (!msg.id) {
          var rej = snippetReadyReject;
          snippetReadyPromise = null;
          snippetReadyResolve = null;
          snippetReadyReject = null;
          if (rej) rej(err);
          failAllSnippetPending(err);
        }
      }
    });
    snippetPort = port;
    return port;
  }

  function ensureSnippetRunner(onStatus) {
    if (window.location.protocol === 'file:') {
      return Promise.reject(new Error('file-protocol'));
    }
    if (snippetReady && snippetPort) {
      return Promise.resolve(snippetPort);
    }
    if (onStatus) snippetStatusCbs.push(onStatus);
    if (!snippetReadyPromise) {
      snippetReadyPromise = fetchPlayManifest().then(function (man) {
        if (!man || !man.bundled || !man.worker) {
          throw new Error('not-bundled');
        }
        var port = connectSnippetPort(root + man.worker);
        return new Promise(function (resolve, reject) {
          snippetReadyResolve = resolve;
          snippetReadyReject = reject;
          port.postMessage({ type: 'init', baseUrl: '', bundled: true });
        });
      }).catch(function (err) {
        snippetReadyPromise = null;
        throw err;
      });
    }
    function dropStatus() {
      if (!onStatus) return;
      var idx = snippetStatusCbs.indexOf(onStatus);
      if (idx >= 0) snippetStatusCbs.splice(idx, 1);
    }
    return snippetReadyPromise.then(function (port) {
      dropStatus();
      return port;
    }, function (err) {
      dropStatus();
      throw err;
    });
  }

  function decodeBase64Utf8(b64) {
    try {
      var bin = atob(b64);
      var bytes = new Uint8Array(bin.length);
      for (var i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
      return new TextDecoder('utf-8').decode(bytes);
    } catch (_) {
      return null;
    }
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
      } else if (ch === '"' || ch === "'") {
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

  function highlightInspectLine(line, kind) {
    if (!line) return '&nbsp;';
    if (/^\s*;/.test(line)) {
      return '<span class="ins-cmt">' + escHtml(line) + '</span>';
    }
    if (kind === 'asm') {
      if (line.charAt(0) !== ' ' && line.charAt(0) !== '\t' && line.endsWith(':')) {
        return '<span class="ins-fn-hdr">' + escHtml(line) + '</span>';
      }
      var semi = line.indexOf('  ;');
      var body = semi >= 0 ? line.slice(0, semi) : line;
      var cmt = semi >= 0 ? line.slice(semi) : '';
      var m = /^(\s*[0-9a-fA-F]+:\s+)([A-Za-z0-9_.]+)(.*)$/.exec(body);
      var out;
      if (m) {
        var rest = escHtml(m[3]).replace(/\b(0x[0-9a-fA-F]+|-?\d+)\b/g, '<span class="ins-num">$1</span>');
        out = '<span class="ins-off">' + escHtml(m[1]) + '</span><span class="ins-op">' + escHtml(m[2]) + '</span>' + rest;
      } else {
        var m2 = /^(\s*)(\.(?:asciz|ascii|quad|long|short|byte|zero))(\s+)(.*)$/.exec(body);
        if (m2) {
          var argHtml = m2[2] === '.asciz' || m2[2] === '.ascii'
            ? '<span class="ins-str">' + escHtml(m2[4]) + '</span>'
            : escHtml(m2[4]).replace(/\b(0x[0-9a-fA-F]+|-?\d+)\b/g, '<span class="ins-num">$1</span>');
          out = escHtml(m2[1]) + '<span class="ins-op">' + escHtml(m2[2]) + '</span>' + escHtml(m2[3]) + argHtml;
        } else {
          var m3 = /^(\s*)([A-Za-z0-9_.]+)(.*)$/.exec(body);
          if (m3) {
            var rest3 = escHtml(m3[3]).replace(/\b(0x[0-9a-fA-F]+|-?\d+)\b/g, '<span class="ins-num">$1</span>');
            out = escHtml(m3[1]) + '<span class="ins-op">' + escHtml(m3[2]) + '</span>' + rest3;
          } else {
            out = escHtml(body);
          }
        }
      }
      if (cmt) out += '<span class="ins-cmt">' + escHtml(cmt) + '</span>';
      return out;
    }
    if (/^(?:fn|data)\s/.test(line)) {
      return '<span class="ins-fn-hdr">' + escHtml(line) + '</span>';
    }
    var locIdx = line.indexOf(' !');
    var lbody = locIdx >= 0 ? line.slice(0, locIdx) : line;
    var lcmt = locIdx >= 0 ? line.slice(locIdx) : '';
    var semiIdx = -1;
    var inStr = false;
    for (var si = 0; si < lbody.length; si++) {
      var ch = lbody.charCodeAt(si);
      if (ch === 34 && (si === 0 || lbody.charCodeAt(si - 1) !== 92)) inStr = !inStr;
      else if (!inStr && ch === 59) { semiIdx = si; break; }
    }
    if (semiIdx >= 0) {
      lcmt = lbody.slice(semiIdx) + lcmt;
      lbody = lbody.slice(0, semiIdx);
    }
    var lirRe = /"(?:\\.|[^"\\])*"|@[A-Za-z0-9_.$]+|\b0x[0-9a-fA-F]+\b|(?<![A-Za-z0-9_])-?\d+\b|\b(?:bb?\d+)\b|\b(?:v\d+|p\d+)\b|%\w+|\b(?:i8|i16|i32|i64|i128|u8|u16|u32|u64|u128|f32|f64|ptr|void|bool|v\d+(?:i8|i16|i32|i64|f32|f64))\b|\b(?:lir|sym|summary|sig|file|range|rel|retseed|ref|total|noalias|readonly|nonnull|cold|align|global|local|ext|fn|data|iconst|fconst|vconst|call|icall|tailcall|ret|br|cbr|jmp|switch|load|store|memcpy|memset|alloca|slot|addr|ptradd|gep|add|addo|sub|subo|mul|mulo|div|sdiv|udiv|rem|srem|urem|and|or|xor|shl|shr|ashr|lshr|neg|not|fadd|fsub|fmul|fdiv|fneg|fma|icmp|fcmp|phi|cast|zext|sext|trunc|bitcast|itof|ftoi|fext|ftrunc|mov|select|splat|vop|extract|insert|shuffle|panic|assume|trap|fence|atomic|asm|unreachable)\b/g;
    var outLir = '';
    var lastIdx = 0;
    var tok;
    while ((tok = lirRe.exec(lbody)) !== null) {
      if (tok.index > lastIdx) outLir += escHtml(lbody.slice(lastIdx, tok.index));
      var t = tok[0];
      var cls = 'ins-op';
      if (t.charCodeAt(0) === 34) cls = 'ins-str';
      else if (t.charCodeAt(0) === 64) cls = 'ins-fn-hdr';
      else if (t.charCodeAt(0) === 37 || /^(?:v|p)\d+$/.test(t)) cls = 'ins-reg';
      else if (/^(?:0x|-?\d)/.test(t)) cls = 'ins-num';
      else if (/^(?:bb?\d+|i8|i16|i32|i64|i128|u8|u16|u32|u64|u128|f32|f64|ptr|void|bool|v\d+(?:i8|i16|i32|i64|f32|f64))$/.test(t)) cls = 'ins-sym';
      outLir += '<span class="' + cls + '">' + escHtml(t) + '</span>';
      lastIdx = lirRe.lastIndex;
    }
    if (lastIdx < lbody.length) outLir += escHtml(lbody.slice(lastIdx));
    if (lcmt) outLir += '<span class="ins-cmt">' + escHtml(lcmt) + '</span>';
    return outLir;
  }
  window.__SC_CODE__.highlightInspectLine = highlightInspectLine;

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

  function renderInspectStageHtml(stage, kind, colorMap) {
    var text = stage && typeof stage.text === 'string' ? stage.text : '';
    var linesMap = stage && Array.isArray(stage.lines) ? stage.lines : [];
    if (!text) {
      return '<div class="play-inspect-empty">No user functions in output (add --std in Custom flags to include std).</div>';
    }
    var rows = text.split('\n');
    if (rows.length > 0 && rows[rows.length - 1] === '') rows.pop();
    var html = [];
    for (var i = 0; i < rows.length; i++) {
      var srcLn = i < linesMap.length ? (linesMap[i] | 0) : 0;
      var cls = 'ins-line';
      var attr = '';
      if (srcLn > 0) {
        var band = colorMap[srcLn];
        if (band !== undefined) cls += ' gb-c' + band;
        attr = ' data-src-line="' + srcLn + '" title="Line ' + srcLn + '"';
      }
      html.push('<div class="' + cls + '"' + attr + '><span class="ins-ln">' + (i + 1) + '</span><span class="ins-code">' + highlightInspectLine(rows[i], kind) + '</span></div>');
    }
    return html.join('');
  }

  function prepareSnippetSource(pre, rawText, forMode) {
    var b64 = pre.getAttribute('data-code-b64');
    var src = b64 ? decodeBase64Utf8(b64) : null;
    if (src === null) src = rawText || '';
    if (forMode === 'test' || forMode === 'bench') {
      return src;
    }
    if (forMode === 'edit' && (/(?:^|\n)\s*@test\b/.test(rawText || '') || /(?:^|\n)\s*@bench\b/.test(rawText || ''))) {
      return rawText || src;
    }
    if (src.indexOf('fn main' + String.fromCharCode(40)) < 0) {
      if (snippetHasTopDecl(src)) {
        var trimmed = src.replace(/\s+$/, '');
        src = trimmed + '\n\npub fn main() i32 {\n    return 0;\n}\n';
      } else {
        var lines = src.trim().split('\n');
        var imps = [];
        var body = [];
        for (var li = 0; li < lines.length; li++) {
          if (body.length === 0 && /^\s*import\s+/.test(lines[li])) imps.push(lines[li]);
          else body.push(lines[li]);
        }
        var bodyTxt = body.join('\n    ');
        var lastTrim = body.length ? body[body.length - 1].trim() : '';
        var hasRet = lastTrim === 'return 0;' || lastTrim.indexOf('return ') === 0;
        var tail = hasRet ? '\n' : '\n    return 0;\n';
        src = (imps.length ? imps.join('\n') + '\n\n' : '') + 'pub fn main() i32 {\n    ' + bodyTxt + tail + '}\n';
      }
    }
    return src;
  }

  function makeCopyBtn(textToCopy) {
    var copyBtn = document.createElement('button');
    copyBtn.type = 'button';
    copyBtn.className = 'code-tool-btn code-tool-copy';
    copyBtn.setAttribute('aria-label', 'Copy code');
    copyBtn.setAttribute('title', 'Copy');
    copyBtn.innerHTML = COPY_ICON_SVG;
    var timer = null;
    copyBtn.addEventListener('click', function () {
      copyText(textToCopy).then(function (ok) {
        if (!ok) return;
        copyBtn.innerHTML = CHECK_ICON_SVG;
        copyBtn.classList.add('copied');
        copyBtn.setAttribute('title', 'Copied');
        if (timer) clearTimeout(timer);
        timer = setTimeout(function () {
          copyBtn.innerHTML = COPY_ICON_SVG;
          copyBtn.classList.remove('copied');
          copyBtn.setAttribute('title', 'Copy');
        }, 1400);
      });
    });
    return copyBtn;
  }

  function initPageContent() {
  // Enhance code blocks using the shared playground editor surface for Super-C snippets,
  // instant VSCode/LSP coloring, inline Run, Edit (Playground), and standardized Copy icon.
  var blocks = document.querySelectorAll('pre.code-block');
  var snippetCount = 0;
  var lspObserver = null;
  if (!isPlayPage && window.location.protocol !== 'file:' && typeof IntersectionObserver === 'function') {
    lspObserver = new IntersectionObserver(function (entries) {
      for (var ei = 0; ei < entries.length; ei++) {
        var en = entries[ei];
        if (!en.isIntersecting) continue;
        var it = en.target && en.target.__scLspItem;
        if (it && !it.queued && !it.done) {
          it.queued = true;
          snippetLspQueue.unshift(it);
          lspObserver.unobserve(en.target);
          pumpLspQueue();
        }
      }
    }, { rootMargin: '250px 0px' });
  }
  activeLspObserver = lspObserver;
  for (var b = 0; b < blocks.length; b++) {
    (function (pre) {
      if (pre.closest('.play-local-loader')) return;
      var code = pre.querySelector('code');
      if (!code) return;
      var rawText = code.textContent || '';
      var displayText = rawText.replace(/\n$/, '');
      var lang = (pre.getAttribute('data-lang') || '').toLowerCase();
      var fence = (pre.getAttribute('data-fence') || '').toLowerCase();
      var isSuperC = lang === 'superc' || lang === 'spc';
      var isInspectLang = lang === 'lir' || lang === 'asm';
      var wrap = document.createElement('div');
      wrap.className = (isSuperC || isInspectLang) ? 'code-wrap code-wrap-sc' : 'code-wrap';
      pre.parentNode.insertBefore(wrap, pre);

      if (isInspectLang) {
        var iHead = document.createElement('div');
        iHead.className = 'play-pane-head code-pane-head';
        var iLabel = document.createElement('span');
        iLabel.className = 'play-pane-label';
        iLabel.textContent = lang;
        var iTools = document.createElement('div');
        iTools.className = 'code-tools-inline';
        iTools.appendChild(makeCopyBtn(displayText));
        iHead.appendChild(iLabel);
        iHead.appendChild(iTools);
        wrap.appendChild(iHead);

        var iEd = document.createElement('div');
        iEd.className = 'play-editor-wrap play-editor-readonly';
        var iGutter = document.createElement('div');
        iGutter.className = 'play-gutter';
        iGutter.setAttribute('aria-hidden', 'true');
        var iStage = document.createElement('div');
        iStage.className = 'play-editor-stage';
        var iSurf = document.createElement('div');
        iSurf.className = 'play-surface';
        var iHl = document.createElement('div');
        iHl.className = 'play-highlight';
        var iLines = displayText.split('\n');
        var iGHtml = [];
        var iOut = [];
        for (var ili = 0; ili < iLines.length; ili++) {
          iGHtml.push('<div class="ed-ln">' + (ili + 1) + '</div>');
          iOut.push('<div class="ed-line">' + highlightInspectLine(iLines[ili], lang) + '</div>');
        }
        iGutter.innerHTML = iGHtml.join('');
        iHl.innerHTML = iOut.join('');
        iSurf.appendChild(iHl);
        iStage.appendChild(iSurf);
        iEd.appendChild(iGutter);
        iEd.appendChild(iStage);
        wrap.appendChild(iEd);
        pre.parentNode.removeChild(pre);
        return;
      }

      if (!isSuperC) {
        wrap.appendChild(pre);
        var plainTools = document.createElement('div');
        plainTools.className = 'code-tools';
        plainTools.appendChild(makeCopyBtn(displayText));
        wrap.appendChild(plainTools);
        return;
      }

      // Build the exact same readonly editor DOM structure as the Playground.
      var head = document.createElement('div');
      head.className = 'play-pane-head code-pane-head';
      var label = document.createElement('span');
      label.className = 'play-pane-label';
      label.textContent = fence === 'compile_fail' ? 'super-c (compile_fail)' : 'super-c';
      var tools = document.createElement('div');
      tools.className = 'code-tools-inline';
      head.appendChild(label);
      head.appendChild(tools);
      wrap.appendChild(head);

      var edWrap = document.createElement('div');
      edWrap.className = 'play-editor-wrap play-editor-readonly';
      var gutter = document.createElement('div');
      gutter.className = 'play-gutter';
      gutter.setAttribute('aria-hidden', 'true');
      var stage = document.createElement('div');
      stage.className = 'play-editor-stage';
      var surface = document.createElement('div');
      surface.className = 'play-surface';
      var hl = document.createElement('div');
      hl.className = 'play-highlight';
      var initial = renderCodeLines(displayText, null);
      gutter.innerHTML = initial.gutterHtml;
      hl.innerHTML = initial.highlightHtml;
      surface.appendChild(hl);
      stage.appendChild(surface);
      edWrap.appendChild(gutter);
      edWrap.appendChild(stage);
      wrap.appendChild(edWrap);
      pre.parentNode.removeChild(pre);

      if (!isPlayPage && fence !== 'ignore' && window.location.protocol !== 'file:') {
        snippetCount += 1;
        var lspItem = { highlightEl: hl, displayText: displayText, job: buildLspJob(pre, displayText), queued: false, done: false };
        if (lspObserver) {
          edWrap.__scLspItem = lspItem;
          lspObserver.observe(edWrap);
        } else {
          lspItem.queued = true;
          snippetLspQueue.push(lspItem);
        }
      }

      if (fence !== 'ignore') {
        var dataTools = (pre.getAttribute('data-tools') || '').toLowerCase().split(',').filter(Boolean);
        var hasTest = /(?:^|\n)\s*@test\b/.test(displayText) || dataTools.indexOf('test') >= 0;
        var hasBench = /(?:^|\n)\s*@bench\b/.test(displayText) || dataTools.indexOf('bench') >= 0;
        var hasHotspot = dataTools.indexOf('hotspot') >= 0;
        var hasInspect = dataTools.indexOf('inspect') >= 0;

        if (!isPlayPage) {
          var outBox = document.createElement('div');
          outBox.className = 'code-output';
          outBox.hidden = true;
          var outHead = document.createElement('div');
          outHead.className = 'code-output-head';
          var outStatus = document.createElement('span');
          outStatus.className = 'code-output-status';
          var outClose = document.createElement('button');
          outClose.type = 'button';
          outClose.className = 'code-output-close';
          outClose.setAttribute('aria-label', 'Hide output');
          outClose.textContent = '\u00d7';
          outHead.appendChild(outStatus);
          outHead.appendChild(outClose);
          var outBody = document.createElement('pre');
          outBody.className = 'code-output-body';
          outBox.appendChild(outHead);
          outBox.appendChild(outBody);

          var inspectPanel = null;
          var inspectBody = null;
          var inspectStage = 'asm';
          var inspectData = null;
          var inspectColorMap = {};
          var inspectTargetSel = null;
          var inspectProfileSel = null;
          var inspectFlagsInp = null;
          var inspectStageBtns = [];
          var inspectHoverLine = 0;

          function clearSnippetGbBands() {
            inspectHoverLine = 0;
            var children = hl.children;
            for (var ci = 0; ci < children.length; ci++) {
              var cl = children[ci].classList;
              cl.remove('gb-active', 'gb-c0', 'gb-c1', 'gb-c2', 'gb-c3', 'gb-c4', 'gb-c5', 'gb-c6', 'gb-c7');
              children[ci].removeAttribute('data-gb-line');
            }
          }

          function applySnippetGbBands() {
            clearSnippetGbBands();
            var children = hl.children;
            for (var ci = 0; ci < children.length; ci++) {
              var ln = ci + 1;
              var band = inspectColorMap[ln];
              if (band !== undefined) {
                children[ci].classList.add('gb-c' + band);
                children[ci].setAttribute('data-gb-line', String(ln));
              }
            }
          }

          function setSnippetGbHover(srcLine) {
            var next = srcLine | 0;
            if (next === inspectHoverLine) return;
            inspectHoverLine = next;
            var children = hl.children;
            for (var ci = 0; ci < children.length; ci++) {
              children[ci].classList.toggle('gb-active', next > 0 && (ci + 1) === next);
            }
            if (inspectBody) {
              var rows = inspectBody.querySelectorAll('.ins-line[data-src-line]');
              for (var ri = 0; ri < rows.length; ri++) {
                var rln = parseInt(rows[ri].getAttribute('data-src-line'), 10) || 0;
                rows[ri].classList.toggle('gb-active', next > 0 && rln === next);
              }
            }
          }

          function renderSnippetInspectStage() {
            if (!inspectBody || !inspectData) return;
            var stage = inspectStage === 'lir'
              ? inspectData.lir
              : inspectStage === 'optlir'
                ? inspectData.optLir
                : inspectData.asm;
            var kind = inspectStage === 'asm' ? 'asm' : 'lir';
            inspectColorMap = buildInspectColorMap(stage);
            inspectBody.innerHTML = renderInspectStageHtml(stage, kind, inspectColorMap);
            applySnippetGbBands();
          }

          function getSnippetInspectOpts() {
            var tv = inspectTargetSel ? String(inspectTargetSel.value || 'linux:x86_64') : 'linux:x86_64';
            var parts = tv.split(':');
            var profile = inspectProfileSel ? String(inspectProfileSel.value || 'release') : 'release';
            var flags = profile === 'custom'
              ? parseCompilerFlags(inspectFlagsInp ? inspectFlagsInp.value : '-O2')
              : ['--profile=' + profile];
            return { target: parts[0] || 'linux', arch: parts[1] || 'x86_64', profile: profile, flags: flags };
          }

          if (hasInspect) {
            inspectPanel = document.createElement('div');
            inspectPanel.className = 'code-inspect-panel';
            inspectPanel.hidden = true;
            var insBar = document.createElement('div');
            insBar.className = 'play-inspect-bar';
            var stGrp = document.createElement('div');
            stGrp.className = 'play-stage-group';
            stGrp.setAttribute('role', 'tablist');
            var stDefs = [['asm', 'Assembly'], ['optlir', 'Opt LIR'], ['lir', 'LIR']];
            for (var si = 0; si < stDefs.length; si++) {
              (function (key, lbl, isFirst) {
                var sb = document.createElement('button');
                sb.type = 'button';
                sb.className = 'play-stage-btn' + (isFirst ? ' active' : '');
                sb.setAttribute('data-stage', key);
                sb.setAttribute('role', 'tab');
                sb.setAttribute('aria-selected', isFirst ? 'true' : 'false');
                sb.textContent = lbl;
                sb.addEventListener('click', function () {
                  inspectStage = key;
                  for (var k = 0; k < inspectStageBtns.length; k++) {
                    var on = inspectStageBtns[k].getAttribute('data-stage') === key;
                    inspectStageBtns[k].classList.toggle('active', on);
                    inspectStageBtns[k].setAttribute('aria-selected', on ? 'true' : 'false');
                  }
                  if (inspectData) renderSnippetInspectStage();
                });
                inspectStageBtns.push(sb);
                stGrp.appendChild(sb);
              })(stDefs[si][0], stDefs[si][1], si === 0);
            }
            insBar.appendChild(stGrp);

            inspectTargetSel = document.createElement('select');
            inspectTargetSel.className = 'play-select play-select-sm';
            inspectTargetSel.setAttribute('aria-label', 'Inspection target and architecture');
            var tgtOpts = [
              ['linux:x86_64', 'Linux (x86_64)'],
              ['linux:aarch64', 'Linux (ARM64)'],
              ['macos:aarch64', 'macOS (ARM64)'],
              ['windows:x86_64', 'Windows (x86_64)'],
              ['wasm:wasm32', 'WASI (Wasm32)']
            ];
            for (var ti = 0; ti < tgtOpts.length; ti++) {
              var op = document.createElement('option');
              op.value = tgtOpts[ti][0];
              op.textContent = tgtOpts[ti][1];
              inspectTargetSel.appendChild(op);
            }
            var det = detectHostTarget();
            var detVal = det.target + ':' + det.arch;
            for (var dj = 0; dj < inspectTargetSel.options.length; dj++) {
              if (inspectTargetSel.options[dj].value === detVal) {
                inspectTargetSel.value = detVal;
                break;
              }
            }
            insBar.appendChild(inspectTargetSel);

            inspectProfileSel = document.createElement('select');
            inspectProfileSel.className = 'play-select play-select-sm';
            inspectProfileSel.setAttribute('aria-label', 'Build profile');
            var profOpts = [
              ['release', 'Release'],
              ['debug', 'Debug'],
              ['bench', 'Bench'],
              ['test', 'Test'],
              ['custom', 'Custom flags']
            ];
            for (var pi = 0; pi < profOpts.length; pi++) {
              var pop = document.createElement('option');
              pop.value = profOpts[pi][0];
              pop.textContent = profOpts[pi][1];
              if (pi === 0) pop.selected = true;
              inspectProfileSel.appendChild(pop);
            }
            insBar.appendChild(inspectProfileSel);

            inspectFlagsInp = document.createElement('input');
            inspectFlagsInp.type = 'text';
            inspectFlagsInp.className = 'play-flags-input';
            inspectFlagsInp.value = '-O2';
            inspectFlagsInp.spellcheck = false;
            inspectFlagsInp.autocomplete = 'off';
            inspectFlagsInp.placeholder = '-O2 -march=x86-64-v3 -fno-vectorize';
            inspectFlagsInp.setAttribute('aria-label', 'Inspect compiler flags');
            inspectFlagsInp.hidden = true;
            insBar.appendChild(inspectFlagsInp);

            inspectBody = document.createElement('div');
            inspectBody.className = 'play-inspect code-inspect-body';
            inspectBody.addEventListener('mousemove', function (ev) {
              var row = ev.target && ev.target.closest ? ev.target.closest('.ins-line[data-src-line]') : null;
              setSnippetGbHover(row ? (parseInt(row.getAttribute('data-src-line'), 10) || 0) : 0);
            });
            inspectBody.addEventListener('mouseleave', function () { setSnippetGbHover(0); });
            hl.addEventListener('mousemove', function (ev) {
              if (!inspectPanel || inspectPanel.hidden || !inspectData) return;
              var elLine = ev.target && ev.target.closest ? ev.target.closest('.ed-line') : null;
              var gln = elLine ? (parseInt(elLine.getAttribute('data-gb-line'), 10) || 0) : 0;
              setSnippetGbHover(gln);
            });
            hl.addEventListener('mouseleave', function () {
              if (inspectPanel && !inspectPanel.hidden) setSnippetGbHover(0);
            });

            inspectPanel.appendChild(insBar);
            inspectPanel.appendChild(inspectBody);
            outBox.appendChild(inspectPanel);
          }

          outClose.addEventListener('click', function () {
            outBox.hidden = true;
            wrap.classList.remove('has-output');
            clearSnippetGbBands();
          });
          wrap.appendChild(outBox);

          var actionBtns = [];
          var runBtn = null;
          var testBtn = null;
          var benchBtn = null;
          var hotspotBtn = null;
          var inspectBtn = null;
          var lintBtn = document.createElement('button');
          lintBtn.type = 'button';
          lintBtn.className = 'code-tool-btn code-tool-lint';
          lintBtn.textContent = 'Lint';
          lintBtn.__scDefaultLabel = 'Lint';

          function setSnippetBusy(busy, activeBtn, busyLabel) {
            for (var bi = 0; bi < actionBtns.length; bi++) {
              var ab = actionBtns[bi];
              ab.disabled = busy;
              ab.textContent = (busy && activeBtn === ab) ? busyLabel : ab.__scDefaultLabel;
            }
          }

          function execSnippet(mode, activeBtn, busyLabel) {
            if (activeBtn && activeBtn.disabled) return;
            var src = prepareSnippetSource(pre, displayText, mode);
            setSnippetBusy(true, activeBtn, busyLabel);
            snippetExecActive += 1;
            outBox.hidden = false;
            wrap.classList.add('has-output');
            outStatus.className = 'code-output-status busy';
            outStatus.textContent = snippetReady ? busyLabel : 'Loading WebAssembly compiler...';
            if (mode === 'inspect' && inspectPanel) {
              outBody.hidden = true;
              inspectPanel.hidden = false;
              inspectBody.innerHTML = '<div class="play-inspect-empty">' + escHtml(outStatus.textContent) + '</div>';
            } else {
              clearSnippetGbBands();
              if (inspectPanel) inspectPanel.hidden = true;
              outBody.hidden = false;
              outBody.classList.toggle('play-hotspot', mode === 'hotspot');
              outBody.textContent = '';
            }

            function showError(msg) {
              setSnippetBusy(false, null, '');
              snippetExecActive = Math.max(0, snippetExecActive - 1);
              setTimeout(pumpLspQueue, 0);
              clearSnippetGbBands();
              if (inspectPanel) inspectPanel.hidden = true;
              outBody.hidden = false;
              outStatus.className = 'code-output-status err';
              outStatus.textContent = 'Unavailable';
              outBody.textContent = '';
              var sp = document.createElement('span');
              sp.className = 'code-output-stderr';
              sp.textContent = msg;
              outBody.appendChild(sp);
            }

            ensureSnippetRunner(function (st) {
              outStatus.textContent = st;
              if (mode === 'inspect' && inspectBody) {
                inspectBody.innerHTML = '<div class="play-inspect-empty">' + escHtml(st) + '</div>';
              }
            }).then(function (port) {
              outStatus.textContent = busyLabel;
              var id = 's_' + (snippetNextId++);
              snippetPending[id] = {
                onResult: function (res) {
                  setSnippetBusy(false, null, '');
                  snippetExecActive = Math.max(0, snippetExecActive - 1);
                  setTimeout(pumpLspQueue, 0);
                  var totalMs = (res.compileMs || 0) + (res.runMs || 0);
                  var exitCode = typeof res.exitCode === 'number' ? res.exitCode : 0;
                  if (mode === 'inspect' && inspectPanel && exitCode === 0 && res.inspect) {
                    inspectData = res.inspect;
                    outBody.hidden = true;
                    inspectPanel.hidden = false;
                    renderSnippetInspectStage();
                    outStatus.className = 'code-output-status ok';
                    outStatus.textContent = res.cached ? 'Inspect ready \u00b7 cached (0 ms)' : ('Inspect ready \u00b7 ' + totalMs + ' ms');
                    return;
                  }
                  if (mode === 'inspect' && inspectPanel) {
                    clearSnippetGbBands();
                    inspectPanel.hidden = true;
                    outBody.hidden = false;
                  }
                  if (mode === 'lint') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Lint clean \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status warn';
                      outStatus.textContent = 'Lint warnings (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'test') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Tests passed \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Tests failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'bench') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Bench finished \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Bench failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'hotspot') {
                    if (exitCode === 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Hotspot ready \u00b7 ' + totalMs + ' ms';
                    } else {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Hotspot failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (mode === 'inspect') {
                    outStatus.className = 'code-output-status err';
                    outStatus.textContent = 'Inspect failed (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                  } else if (fence === 'compile_fail') {
                    var errText = res.stderr || '';
                    var isCrash = errText.indexOf('panic:') >= 0 || errText.indexOf('assertion failed:') >= 0 || errText.indexOf('Runtime trap:') >= 0;
                    if (isCrash) {
                      outStatus.className = 'code-output-status err';
                      outStatus.textContent = 'Compiler crash (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    } else if (exitCode !== 0) {
                      outStatus.className = 'code-output-status ok';
                      outStatus.textContent = 'Expected compile error (exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms)';
                    } else {
                      outStatus.className = 'code-output-status warn';
                      outStatus.textContent = 'Compiled without error (exit 0 \u00b7 ' + totalMs + ' ms)';
                    }
                  } else if (exitCode === 0) {
                    outStatus.className = 'code-output-status ok';
                    outStatus.textContent = 'Exit 0 \u00b7 ' + totalMs + ' ms';
                  } else {
                    outStatus.className = 'code-output-status err';
                    outStatus.textContent = 'Exit ' + exitCode + ' \u00b7 ' + totalMs + ' ms';
                  }
                  outBody.textContent = '';
                  var hasOut = !!(res.stdout && res.stdout.length);
                  var hasErr = !!(res.stderr && res.stderr.length);
                  if (hasOut) {
                    outBody.appendChild(document.createTextNode(res.stdout));
                  }
                  if (hasErr) {
                    if (hasOut && res.stdout.charAt(res.stdout.length - 1) !== '\n') {
                      outBody.appendChild(document.createTextNode('\n'));
                    }
                    var errSpan = document.createElement('span');
                    errSpan.className = 'code-output-stderr';
                    errSpan.textContent = res.stderr;
                    outBody.appendChild(errSpan);
                  }
                  if (!hasOut && !hasErr) {
                    var emptySpan = document.createElement('span');
                    emptySpan.className = 'code-output-empty';
                    emptySpan.textContent = mode === 'lint' ? 'No lint warnings.' : '(no output)';
                    outBody.appendChild(emptySpan);
                  }
                },
                onError: function (err) {
                  showError(err && err.message ? err.message : String(err));
                }
              };
              var execOpts = mode === 'inspect' ? getSnippetInspectOpts() : {};
              port.postMessage({ type: 'exec', id: id, mode: mode, code: src, opts: execOpts });
            }).catch(function (err) {
              var m = err && err.message ? err.message : String(err);
              if (m === 'file-protocol') {
                showError('Inline execution requires serving docs over HTTP (for example: python3 -m http.server -d build/doc). Click Edit to open the Playground.');
              } else if (m === 'not-bundled') {
                showError('WebAssembly compiler bundle is not staged in this docs build. Click Edit to open the Playground.');
              } else {
                showError(m);
              }
            });
          }

          if (fence !== 'no_run') {
            runBtn = document.createElement('button');
            runBtn.type = 'button';
            runBtn.className = 'code-tool-btn code-tool-run';
            runBtn.textContent = 'Run';
            runBtn.__scDefaultLabel = 'Run';
            runBtn.addEventListener('click', function () {
              execSnippet('run', runBtn, 'Running...');
            });
            actionBtns.push(runBtn);
            tools.appendChild(runBtn);
          }

          if (hasTest) {
            testBtn = document.createElement('button');
            testBtn.type = 'button';
            testBtn.className = 'code-tool-btn ' + (runBtn ? 'code-tool-test' : 'code-tool-run');
            testBtn.textContent = 'Test';
            testBtn.__scDefaultLabel = 'Test';
            testBtn.addEventListener('click', function () {
              execSnippet('test', testBtn, 'Testing...');
            });
            actionBtns.push(testBtn);
            tools.appendChild(testBtn);
          }

          if (hasBench) {
            benchBtn = document.createElement('button');
            benchBtn.type = 'button';
            benchBtn.className = 'code-tool-btn ' + (runBtn || testBtn ? 'code-tool-bench' : 'code-tool-run');
            benchBtn.textContent = 'Bench';
            benchBtn.__scDefaultLabel = 'Bench';
            benchBtn.addEventListener('click', function () {
              execSnippet('bench', benchBtn, 'Benchmaxxing...');
            });
            actionBtns.push(benchBtn);
            tools.appendChild(benchBtn);
          }

          if (hasHotspot) {
            hotspotBtn = document.createElement('button');
            hotspotBtn.type = 'button';
            hotspotBtn.className = 'code-tool-btn code-tool-hotspot';
            hotspotBtn.textContent = 'Hotspot';
            hotspotBtn.__scDefaultLabel = 'Hotspot';
            hotspotBtn.addEventListener('click', function () {
              execSnippet('hotspot', hotspotBtn, 'Analyzing...');
            });
            actionBtns.push(hotspotBtn);
            tools.appendChild(hotspotBtn);
          }

          if (hasInspect) {
            inspectBtn = document.createElement('button');
            inspectBtn.type = 'button';
            inspectBtn.className = 'code-tool-btn code-tool-inspect';
            inspectBtn.textContent = 'Inspect';
            inspectBtn.__scDefaultLabel = 'Inspect';
            inspectBtn.addEventListener('click', function () {
              execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
            actionBtns.push(inspectBtn);
            tools.appendChild(inspectBtn);
            inspectTargetSel.addEventListener('change', function () {
              if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
            inspectProfileSel.addEventListener('change', function () {
              inspectFlagsInp.hidden = inspectProfileSel.value !== 'custom';
              if (inspectProfileSel.value === 'custom') {
                if (!inspectFlagsInp.value.trim()) inspectFlagsInp.value = '-O2';
                inspectFlagsInp.focus();
              }
              if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
            inspectFlagsInp.addEventListener('keydown', function (ev) {
              if (ev.key === 'Enter') {
                ev.preventDefault();
                if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
              }
            });
            inspectFlagsInp.addEventListener('change', function () {
              if (!inspectPanel.hidden) execSnippet('inspect', inspectBtn, 'Inspecting...');
            });
          }

          lintBtn.addEventListener('click', function () {
            execSnippet('lint', lintBtn, 'Linting...');
          });
          actionBtns.push(lintBtn);
          tools.appendChild(lintBtn);
        }

        var editBtn = document.createElement('button');
        editBtn.type = 'button';
        editBtn.className = 'code-tool-btn code-tool-edit';
        editBtn.textContent = 'Edit';
        editBtn.addEventListener('click', function () {
          var src = prepareSnippetSource(pre, displayText, 'edit');
          try { sessionStorage.setItem('sc_play_snippet', src); } catch (_) {}
          navigateTo(root + 'play.html');
        });
        tools.appendChild(editBtn);
      }
      tools.appendChild(makeCopyBtn(displayText));
    })(blocks[b]);
  }

  // Home page Index Drawer controller.
  var drawer = document.getElementById('index-drawer');
  var drawerBackdrop = document.getElementById('index-drawer-backdrop');
  activeDrawer = drawer;
  activeDrawerBackdrop = drawerBackdrop;
  var drawerOpenBtn = document.getElementById('index-drawer-open');
  var drawerCloseBtn = document.getElementById('index-drawer-close');
  function setDrawerOpen(open) {
    if (!drawer || !drawerBackdrop) return;
    drawer.classList.toggle('open', open);
    drawerBackdrop.hidden = !open;
  }
  if (drawerOpenBtn) drawerOpenBtn.addEventListener('click', function () { setDrawerOpen(true); });
  if (drawerCloseBtn) drawerCloseBtn.addEventListener('click', function () { setDrawerOpen(false); });
  if (drawerBackdrop) drawerBackdrop.addEventListener('click', function () { setDrawerOpen(false); });

  // Home page interactive compiler pipeline diagram.
  var homePipe = document.getElementById('home-pipeline');
  if (homePipe) {
    var PIPE_SRC = [
      'pub fn clamp_percent(x: i32, lo: i32, hi: i32) i32',
      '    requires lo <= hi',
      '    ensures |r| r >= lo && r <= hi',
      '{',
      '    if x < lo { return lo; }',
      '    if x > hi { return hi; }',
      '    return x;',
      '}',
      '',
      'pub fn main() i32 {',
      '    return clamp_percent(140, 0, 100) - 100;',
      '}'
    ].join('\n');

    var PIPE_STAGES = [
      {
        step: 'STAGE 01 / 05',
        badge: 'Parallel AST & HIR',
        trace: '12 lines .spc',
        title: 'Parse, Resolve & Type Freeze',
        desc: 'Reads user modules in parallel while loading the cached std prelude image, desugars language sugar into HIR per module, runs component-scheduled type inference, and freezes the package type table.',
        facts: [
          ['Input', 'Source modules + cached std prelude image'],
          ['Passes', '@platform filter, resolve + HIR desugar, typecheck, freeze'],
          ['Invariant', 'Semantic tables are immutable after typecheck']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-01-pipeline-and-ir.html',
        linkLabel: 'Read Ch. 16.1: Compiler Pipeline & IR \u2192',
        artName: 'clamp_percent.spc',
        artTag: 'Super-C Source',
        kind: 'source',
        text: PIPE_SRC
      },
      {
        step: 'STAGE 02 / 05',
        badge: '0 runtime checks',
        trace: '0 checks',
        title: 'Borrow Check, Drops & Proofs',
        desc: 'Lowers function bodies to Core IR in parallel 64-item chunks, replays the loan event tape, elaborates deterministic Free destructors, verifies bounded recursion, and proves contracts statically.',
        facts: [
          ['Ownership', 'Single-owner moves, region loans, deterministic Free drops'],
          ['Contracts', 'requires / ensures / invariant discharged at compile time'],
          ['IR Export', 'Proven relation facts (rel, total) flow directly into LIR']
        ],
        linkHref: 'guides/book-11-contracts-and-proofs-01-contracts-and-invariants.html',
        linkLabel: 'Read Ch. 11.1: Contracts & Static Proofs \u2192',
        artName: 'clamp_percent',
        artTag: 'Borrow & Proof Ledger',
        kind: 'proof',
        proofs: [
          { tag: 'PASS', cls: '', body: 'Loans & Drops: 0 active borrows, 0 heap drops', sub: 'All parameters and locals are Copy i32 scalars; no destructor calls emitted.' },
          { tag: 'PROVED', cls: '', body: 'Call precondition: lo <= hi  (0 <= 100)', sub: 'Discharged statically at clamp_percent(140, 0, 100) in main.' },
          { tag: 'PROVED', cls: '', body: 'Postcondition: r >= lo && r <= hi', sub: 'Verified across all three return paths using path-sensitive constraints.' },
          { tag: 'IR FACT', cls: 'accent', body: 'rel p1 p2 s 3  \u00b7  rel p1 ret s 3  \u00b7  rel ret p2 s 3  \u00b7  total', sub: 'Carried into LIR so callers can eliminate downstream range and overflow checks.' },
          { tag: 'ELIDED', cls: 'accent', body: '0 contract guard branches emitted into machine code', sub: 'Contracts cost zero bytes and zero cycles in release binaries.' }
        ]
      },
      {
        step: 'STAGE 03 / 05',
        badge: 'SSA LIR lowered',
        trace: '15 LIR ops',
        title: 'Specialize, Elide & Lower',
        desc: 'Collects reachable generic instances via InstGraph, runs Core IR inlining, eliminates proved bounds checks, promotes non-escaping heap allocations to stack slots, and lowers each function to SSA LIR.',
        facts: [
          ['Specialize', 'Reachable InstGraph monomorphization + Core IR inliner'],
          ['Eliminate', 'Bounds-check elimination (BCE) + heap-to-stack (H2S)'],
          ['Memory', 'Front-end AST arenas are freed before backend codegen']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-01-pipeline-and-ir.html',
        linkLabel: 'Read Ch. 16.1: Core IR to SSA LIR \u2192',
        artName: 'clamp_percent',
        artTag: 'Unoptimized LIR',
        kind: 'lir',
        text: [
          'fn @clamp_percent',
          '  sig (i32, i32, i32) -> i32',
          '  rel p1 p2 s 3',
          '  rel p1 ret s 3',
          '  rel ret p2 s 3',
          '  total',
          'b0(v0: i32, v1: i32, v2: i32):',
          '  v3 = icmp.slt v0, v1',
          '  br v3, b4, b1',
          'b1:',
          '  v4 = icmp.sgt v0, v2',
          '  br v4, b3, b2',
          'b2:',
          '  ret v0',
          'b3:',
          '  ret v2',
          'b4:',
          '  ret v1'
        ].join('\n')
      },
      {
        step: 'STAGE 04 / 05',
        badge: '5 blocks \u2192 1 block',
        trace: '5 Opt-LIR ops',
        title: 'SSA Optimizer & Constant-Time',
        desc: 'Optimizes SSA LIR with content-addressed per-TU caching: collapses branches via if-conversion into select ops, folds constants and overflow panics, vectorizes loops, and checks @constant_time code.',
        facts: [
          ['Opt Passes', 'GVN, LICM, SROA, if-conversion, constant folding, SLP'],
          ['Security', 'Secret-taint @constant_time verification before mark strip'],
          ['Result', 'clamp_percent becomes branchless; main folds to 0']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-02-lir-optimizer.html',
        linkLabel: 'Read Ch. 16.2: The LIR Optimizer \u2192',
        artName: 'clamp_percent + main',
        artTag: 'Optimized LIR (Release)',
        kind: 'lir',
        text: [
          'fn @clamp_percent',
          '  sig (i32, i32, i32) -> i32',
          '  rel p1 p2 s 3',
          '  rel p1 ret s 3',
          '  rel ret p2 s 3',
          '  total',
          'b0(v0: i32, v1: i32, v2: i32):',
          '  v3 = icmp.slt v0, v1',
          '  v4 = icmp.sgt v0, v2',
          '  v5 = select.i32 v4, v2, v0',
          '  v6 = select.i32 v3, v1, v5',
          '  ret v6',
          '',
          'fn @main',
          '  sig () -> i32',
          'b0:',
          '  v0 = iconst.i32 0',
          '  ret v0'
        ].join('\n')
      },
      {
        step: 'STAGE 05 / 05',
        badge: '5 insns \u00b7 0 branches',
        trace: '5 ARM64 insns',
        title: 'Direct Native Codegen & Linker',
        desc: 'Emits native ARM64, x86-64, or WebAssembly machine code in parallel with zero LLVM dependency, or writes readable strict C11 with --emit-c. Links binaries directly with Super-C\u2019s own linker.',
        facts: [
          ['Backends', 'a64gen (ARM64), x64gen (x86-64), wasmgen (Wasm32), C11'],
          ['Linker', 'Built-in Mach-O, ELF, PE, and Wasm linker (libc only)'],
          ['Determinism', '--jobs=N matches --jobs=1; byte-identical 2x fixpoint']
        ],
        linkHref: 'guides/book-16-for-the-compiler-nerds-03-native-codegen-and-linker.html',
        linkLabel: 'Read Ch. 16.3: Native Codegen & Linker \u2192',
        artName: 'clamp_percent + main',
        artTag: 'ARM64 Release',
        kind: 'asm',
        arm64: [
          'clamp_percent:',
          '  0000:  cmp w0, w2',
          '  0004:  csel w3, w2, w0, gt',
          '  0008:  cmp w0, w1',
          '  000c:  csel w0, w1, w3, lt',
          '  0010:  ret',
          '',
          'main:',
          '  0000:  mov w0, #0',
          '  0004:  ret'
        ].join('\n'),
        x64: [
          'clamp_percent:',
          '  0000:  cmpl %edx, %edi',
          '  0002:  movq %rdi, %rax',
          '  0005:  cmovgl %edx, %eax',
          '  0008:  cmpl %esi, %edi',
          '  000a:  cmovll %esi, %eax',
          '  000d:  retq',
          '',
          'main:',
          '  0000:  xorl %eax, %eax',
          '  0002:  retq'
        ].join('\n')
      }
    ];

    var pipeNodes = homePipe.querySelectorAll('.pipe-node');
    var pipeFill = document.getElementById('sc-pipe-fill');
    var pipeStep = document.getElementById('sc-pipe-step');
    var pipeBadge = document.getElementById('sc-pipe-badge');
    var pipeTitle = document.getElementById('sc-pipe-title');
    var pipeDesc = document.getElementById('sc-pipe-desc');
    var pipeFacts = document.getElementById('sc-pipe-facts');
    var pipeLink = document.getElementById('sc-pipe-link');
    var pipeArtName = document.getElementById('sc-pipe-art-name');
    var pipeArtTag = document.getElementById('sc-pipe-art-tag');
    var pipeArchBox = document.getElementById('sc-pipe-arch');
    var pipeArchBtns = homePipe.querySelectorAll('.pipe-arch-btn');
    var pipeView = document.getElementById('sc-pipe-view');
    var pipeTrace = document.getElementById('sc-pipe-trace');
    var pipePrev = document.getElementById('sc-pipe-prev');
    var pipeNext = document.getElementById('sc-pipe-next');
    var pipePlay = document.getElementById('sc-pipe-play');
    var curStage = 0;
    var curArch = 'arm64';

    function renderInspectLines(text, kind) {
      var lines = String(text || '').split('\n');
      if (lines.length > 0 && lines[lines.length - 1] === '') lines.pop();
      var html = [];
      for (var i = 0; i < lines.length; i++) {
        html.push('<div class="ins-line"><span class="ins-ln">' + (i + 1) + '</span><span class="ins-code">' + highlightInspectLine(lines[i], kind) + '</span></div>');
      }
      return html.join('');
    }

    function renderPipeTrace() {
      if (!pipeTrace) return;
      var parts = [];
      for (var i = 0; i < PIPE_STAGES.length; i++) {
        if (i > 0) parts.push('<span class="pipe-trace-arrow" aria-hidden="true">\u2192</span>');
        var cls = 'pipe-trace-step' + (i === curStage ? ' active' : (i < curStage ? ' passed' : ''));
        var lbl = (i === 4 && curArch === 'x64') ? '6 x86-64 insns' : PIPE_STAGES[i].trace;
        parts.push('<button type="button" class="' + cls + '" data-stage="' + i + '">' + escHtml(lbl) + '</button>');
      }
      pipeTrace.innerHTML = parts.join('');
      var btns = pipeTrace.querySelectorAll('.pipe-trace-step');
      for (var b = 0; b < btns.length; b++) {
        btns[b].addEventListener('click', function () {
          selectStage(parseInt(this.getAttribute('data-stage'), 10));
        });
      }
    }

    function selectStage(idx) {
      if (idx < 0 || idx >= PIPE_STAGES.length) return;
      curStage = idx;
      var st = PIPE_STAGES[idx];
      for (var i = 0; i < pipeNodes.length; i++) {
        var isAct = i === idx;
        var isPass = i < idx;
        pipeNodes[i].classList.toggle('active', isAct);
        pipeNodes[i].classList.toggle('passed', isPass);
        pipeNodes[i].setAttribute('aria-selected', isAct ? 'true' : 'false');
      }
      if (pipeFill) {
        var pct = (idx / (PIPE_STAGES.length - 1)) * 100;
        pipeFill.style.width = pct + '%';
      }
      if (pipeStep) pipeStep.textContent = st.step;
      if (pipeBadge) {
        pipeBadge.textContent = (st.kind === 'asm' && curArch === 'x64') ? '6 insns \u00b7 0 branches' : st.badge;
      }
      if (pipeTitle) pipeTitle.textContent = st.title;
      if (pipeDesc) pipeDesc.textContent = st.desc;
      if (pipeFacts) {
        var fHtml = [];
        for (var fi = 0; fi < st.facts.length; fi++) {
          fHtml.push('<div class="pipe-fact-row"><dt>' + escHtml(st.facts[fi][0]) + '</dt><dd>' + escHtml(st.facts[fi][1]) + '</dd></div>');
        }
        pipeFacts.innerHTML = fHtml.join('');
      }
      if (pipeLink) {
        pipeLink.setAttribute('href', root + st.linkHref);
        pipeLink.textContent = st.linkLabel;
      }
      if (pipeArtName) pipeArtName.textContent = st.artName;
      if (pipeArtTag) {
        pipeArtTag.textContent = st.kind === 'asm'
          ? (curArch === 'x64' ? 'x86-64 Release (x64gen)' : 'ARM64 Release (a64gen)')
          : st.artTag;
      }
      if (pipeArchBox) pipeArchBox.hidden = st.kind !== 'asm';
      for (var ai = 0; ai < pipeArchBtns.length; ai++) {
        pipeArchBtns[ai].classList.toggle('active', pipeArchBtns[ai].getAttribute('data-arch') === curArch);
      }
      if (pipeView) {
        if (st.kind === 'source') {
          var rendered = renderCodeLines(st.text, null);
          pipeView.innerHTML = '<div class="pipe-src-grid"><div class="pipe-src-gutter" aria-hidden="true">' + rendered.gutterHtml + '</div><div class="pipe-src-code">' + rendered.highlightHtml + '</div></div>';
        } else if (st.kind === 'proof') {
          var pHtml = ['<div class="pipe-proof-list">'];
          for (var pi = 0; pi < st.proofs.length; pi++) {
            var pf = st.proofs[pi];
            pHtml.push('<div class="pipe-proof-item"><span class="pipe-proof-tag' + (pf.cls ? ' ' + pf.cls : '') + '">' + escHtml(pf.tag) + '</span><div class="pipe-proof-body">' + escHtml(pf.body) + '<span class="pipe-proof-sub">' + escHtml(pf.sub) + '</span></div></div>');
          }
          pHtml.push('</div>');
          pipeView.innerHTML = pHtml.join('');
        } else if (st.kind === 'lir') {
          pipeView.innerHTML = renderInspectLines(st.text, 'lir');
        } else if (st.kind === 'asm') {
          pipeView.innerHTML = renderInspectLines(curArch === 'x64' ? st.x64 : st.arm64, 'asm');
        }
        pipeView.scrollTop = 0;
      }
      if (pipePrev) pipePrev.disabled = idx === 0;
      if (pipeNext) pipeNext.disabled = idx === PIPE_STAGES.length - 1;
      renderPipeTrace();
    }

    for (var ni = 0; ni < pipeNodes.length; ni++) {
      pipeNodes[ni].addEventListener('click', function () {
        selectStage(parseInt(this.getAttribute('data-stage'), 10));
      });
      pipeNodes[ni].addEventListener('keydown', function (ev) {
        var cur = parseInt(this.getAttribute('data-stage'), 10);
        if (ev.key === 'ArrowRight' && cur < PIPE_STAGES.length - 1) {
          ev.preventDefault();
          selectStage(cur + 1);
          pipeNodes[cur + 1].focus();
        } else if (ev.key === 'ArrowLeft' && cur > 0) {
          ev.preventDefault();
          selectStage(cur - 1);
          pipeNodes[cur - 1].focus();
        }
      });
    }
    for (var bi = 0; bi < pipeArchBtns.length; bi++) {
      pipeArchBtns[bi].addEventListener('click', function () {
        curArch = this.getAttribute('data-arch') || 'arm64';
        selectStage(curStage);
      });
    }
    if (pipePrev) pipePrev.addEventListener('click', function () { selectStage(curStage - 1); });
    if (pipeNext) pipeNext.addEventListener('click', function () { selectStage(curStage + 1); });
    if (pipePlay) {
      pipePlay.addEventListener('click', function () {
        try { sessionStorage.setItem('sc_play_snippet', PIPE_SRC); } catch (_) {}
      });
    }
    selectStage(0);
  }

  // Compare page column spotlight filter.
  var cmpTable = document.getElementById('sc-cmp-table');
  if (cmpTable) {
    var cmpBtns = document.querySelectorAll('[data-cmp-focus]');
    var cmpCells = cmpTable.querySelectorAll('[data-cmp-col]');
    for (var ci = 0; ci < cmpBtns.length; ci++) {
      cmpBtns[ci].addEventListener('click', function () {
        var target = this.getAttribute('data-cmp-focus') || 'all';
        for (var j = 0; j < cmpBtns.length; j++) cmpBtns[j].classList.toggle('active', cmpBtns[j] === this);
        for (var k = 0; k < cmpCells.length; k++) {
          var col = cmpCells[k].getAttribute('data-cmp-col');
          cmpCells[k].classList.toggle('cmp-dim', target !== 'all' && col !== target);
          cmpCells[k].classList.toggle('cmp-focus', target !== 'all' && col === target);
        }
      });
    }
  }

  // Host target + architecture detection for main hero and install page.
  var heroInstall = document.getElementById('sc-hero-install');
  var instQuickH = document.getElementById('inst-quick-h');
  if (heroInstall || instQuickH) {
    var HOST_TARGETS = {
      'macos-arm64': {
        shortLabel: 'macOS ARM64',
        pill: 'Detected: macOS ARM64',
        cmdLabel: 'macOS (Apple Silicon \u00b7 arm64) \u00b7 Shell installer',
        cmd: 'curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh\nexport PATH="$HOME/.super-c/bin:$PATH"\nsuper-c new hello && cd hello && super-c run',
        note: 'Installs the latest macOS ARM64 release binary plus std/, ffi/, and prebuilt std proof caches into ~/.super-c, updates PATH, and runs your first project.',
        archive: 'super-c-macos-arm64.tar.gz',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-macos-arm64.tar.gz'
      },
      'linux-x86_64': {
        shortLabel: 'Linux x86-64',
        pill: 'Detected: Linux x86-64',
        cmdLabel: 'Linux (x86_64) \u00b7 Shell installer',
        cmd: 'curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh\nexport PATH="$HOME/.super-c/bin:$PATH"\nsuper-c new hello && cd hello && super-c run',
        note: 'Installs the latest Linux x86-64 release binary plus std/, ffi/, and prebuilt std proof caches into ~/.super-c, updates PATH, and runs your first project.',
        archive: 'super-c-linux-x86_64.tar.gz',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-linux-x86_64.tar.gz'
      },
      'linux-aarch64': {
        shortLabel: 'Linux ARM64',
        pill: 'Detected: Linux ARM64',
        cmdLabel: 'Linux (aarch64) \u00b7 Shell installer',
        cmd: 'curl -fsSL https://antoinebastide47.github.io/super-c/install.sh | sh\nexport PATH="$HOME/.super-c/bin:$PATH"\nsuper-c new hello && cd hello && super-c run',
        note: 'Installs the latest Linux ARM64 release binary plus std/, ffi/, and prebuilt std proof caches into ~/.super-c, updates PATH, and runs your first project.',
        archive: 'super-c-linux-aarch64.tar.gz',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-linux-aarch64.tar.gz'
      },
      'windows-x86_64': {
        shortLabel: 'Windows x86-64',
        pill: 'Detected: Windows x86-64',
        cmdLabel: 'Windows (x86_64) \u00b7 PowerShell download & unpack',
        cmd: 'irm https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-windows-x86_64.zip -OutFile super-c.zip; Expand-Archive super-c.zip -DestinationPath "$HOME\\.super-c" -Force\n$env:PATH = "$HOME\\.super-c\\super-c-windows-x86_64;$env:PATH"\nsuper-c new hello; cd hello; super-c run',
        note: 'Downloads and unpacks the Windows x86-64 release archive into %USERPROFILE%\\.super-c, adds it to PATH for the current shell, and runs your first project.',
        archive: 'super-c-windows-x86_64.zip',
        url: 'https://github.com/AntoineBastide47/super-c/releases/latest/download/super-c-windows-x86_64.zip'
      }
    };

    function detectMacGpuArch() {
      try {
        var c = document.createElement('canvas');
        var gl = c.getContext('webgl') || c.getContext('experimental-webgl');
        if (!gl) return '';
        var ext = gl.getExtension('WEBGL_debug_renderer_info');
        var r = ext ? String(gl.getParameter(ext.UNMASKED_RENDERER_WEBGL) || '') : String(gl.getParameter(gl.RENDERER) || '');
        if (/apple\s*(m\d|gpu)/i.test(r)) return 'arm';
        if (/intel|amd|radeon|nvidia/i.test(r)) return 'x86';
      } catch (_) {}
      return '';
    }

    function resolveHostKey(osRaw, archRaw, uaRaw, allowWebgl) {
      var ua = String(uaRaw || '');
      var osS = String(osRaw || '');
      var archS = String(archRaw || '');
      if (/android|iphone|ipad|ipod/i.test(ua)) return '';
      var isIpadDesktop = /mac/i.test(osS || ua) && typeof navigator !== 'undefined' && navigator.maxTouchPoints > 1;
      if (isIpadDesktop) return '';
      var os = '';
      if (/mac/i.test(osS) || /macintosh|mac os x/i.test(ua)) os = 'macos';
      else if (/win/i.test(osS) || /windows/i.test(ua)) os = 'windows';
      else if (/linux/i.test(osS) || /linux/i.test(ua)) os = 'linux';
      if (!os) return '';

      var arch = '';
      if (/arm|aarch64/i.test(archS)) arch = 'arm';
      else if (/x86|x64|amd64|win64|wow64/i.test(archS)) arch = 'x86';
      if (!arch) {
        if (/aarch64|arm64/i.test(ua)) arch = 'arm';
        else if (/x86_64|x64|amd64|win64|wow64/i.test(ua)) arch = 'x86';
      }
      if (os === 'macos' && !arch && allowWebgl) arch = detectMacGpuArch();
      if (os === 'macos') return arch === 'arm' ? 'macos-arm64' : '';
      if (os === 'linux') return arch === 'arm' ? 'linux-aarch64' : (arch === 'x86' ? 'linux-x86_64' : '');
      if (os === 'windows') return arch === 'x86' ? 'windows-x86_64' : '';
      return '';
    }

    function applyHostTarget(key) {
      var info = key ? HOST_TARGETS[key] : null;
      if (!info) return;
      if (heroInstall) heroInstall.textContent = 'Install for ' + info.shortLabel;
      if (instQuickH) instQuickH.textContent = 'Install for ' + info.shortLabel;
      var pill = document.getElementById('inst-detected-pill');
      if (pill) {
        pill.textContent = info.pill;
        pill.hidden = false;
      }
      var direct = document.getElementById('inst-direct-link');
      if (direct) {
        direct.setAttribute('href', info.url);
        direct.textContent = 'Download ' + info.archive + ' \u2193';
        direct.hidden = false;
      }
      var note = document.getElementById('inst-quick-note');
      if (note) note.textContent = info.note;
      var lbl = document.getElementById('inst-cmd-label');
      if (lbl) lbl.textContent = info.cmdLabel;
      var codeEl = document.getElementById('inst-cmd-code');
      if (codeEl) codeEl.textContent = info.cmd;
      var copyBtn = document.getElementById('inst-cmd-copy');
      if (copyBtn) copyBtn.setAttribute('data-copy-text', info.cmd);
      var rows = document.querySelectorAll('tr[data-target-id]');
      for (var ri = 0; ri < rows.length; ri++) {
        var isMatch = rows[ri].getAttribute('data-target-id') === key;
        rows[ri].classList.toggle('inst-row-match', isMatch);
        var oldBadge = rows[ri].querySelector('.inst-host-badge');
        if (oldBadge && !isMatch) oldBadge.parentNode.removeChild(oldBadge);
        if (isMatch && !oldBadge) {
          var th = rows[ri].querySelector('th');
          if (th) {
            var b = document.createElement('span');
            b.className = 'status-pill ok inst-host-badge';
            b.textContent = 'Detected';
            th.appendChild(b);
          }
        }
      }
    }

    if (hostKeyResolved) {
      if (cachedHostKey) applyHostTarget(cachedHostKey);
    } else {
      var navUa = (typeof navigator !== 'undefined' && navigator.userAgent) ? navigator.userAgent : '';
      var navPlat = (typeof navigator !== 'undefined' && navigator.platform) ? navigator.platform : '';
      var uadPlat = (typeof navigator !== 'undefined' && navigator.userAgentData && navigator.userAgentData.platform) ? navigator.userAgentData.platform : '';
      var syncKey = resolveHostKey(uadPlat || navPlat, navPlat, navUa, false);
      if (syncKey) {
        cachedHostKey = syncKey;
        hostKeyResolved = true;
        applyHostTarget(syncKey);
      } else if (typeof navigator !== 'undefined' && navigator.userAgentData && navigator.userAgentData.getHighEntropyValues) {
        navigator.userAgentData.getHighEntropyValues(['architecture', 'platform']).then(function (vals) {
          var hiKey = resolveHostKey(vals.platform || uadPlat || navPlat, vals.architecture || '', navUa, false);
          if (!hiKey) hiKey = resolveHostKey(vals.platform || uadPlat || navPlat, vals.architecture || '', navUa, true);
          cachedHostKey = hiKey;
          hostKeyResolved = true;
          if (hiKey) applyHostTarget(hiKey);
        }, function () {
          setTimeout(function () {
            cachedHostKey = resolveHostKey(uadPlat || navPlat, navPlat, navUa, true);
            hostKeyResolved = true;
            if (cachedHostKey) applyHostTarget(cachedHostKey);
          }, 0);
        });
      } else {
        setTimeout(function () {
          cachedHostKey = resolveHostKey(uadPlat || navPlat, navPlat, navUa, true);
          hostKeyResolved = true;
          if (cachedHostKey) applyHostTarget(cachedHostKey);
        }, 0);
      }
    }
  }

  // Install / Benchmarks one-click copy buttons.
  var instCopyBtns = document.querySelectorAll('.inst-copy-btn[data-copy-text]');
  for (var ic = 0; ic < instCopyBtns.length; ic++) {
    instCopyBtns[ic].addEventListener('click', function () {
      var btn = this;
      var txt = btn.getAttribute('data-copy-text') || '';
      if (!txt) return;
      var finish = function () {
        btn.textContent = 'Copied';
        setTimeout(function () { btn.textContent = 'Copy'; }, 1400);
      };
      if (navigator && navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(txt).then(finish, function () {});
      } else {
        try {
          var ta = document.createElement('textarea');
          ta.value = txt;
          ta.style.position = 'fixed';
          ta.style.opacity = '0';
          document.body.appendChild(ta);
          ta.select();
          document.execCommand('copy');
          document.body.removeChild(ta);
          finish();
        } catch (_) {}
      }
    });
  }

  // Pre-warm the WebAssembly playground once per tab session. With soft navigation keeping
  // this window alive, the SharedWorker (or fallback Worker) stays warm across every page.
  if (window.location.protocol !== 'file:' && !isPlayPage && !snippetReady && (!prewarmTriggered || snippetCount > 0)) {
    prewarmTriggered = true;
    var hasSnippetsToColor = snippetCount > 0;
    var scheduleWarm = hasSnippetsToColor
      ? function (fn) {
          if (window.requestAnimationFrame) {
            window.requestAnimationFrame(function () { setTimeout(fn, 0); });
          } else {
            setTimeout(fn, 0);
          }
        }
      : (window.requestIdleCallback
          ? function (fn) { window.requestIdleCallback(fn, { timeout: 2500 }); }
          : function (fn) { setTimeout(fn, 1200); });
    scheduleWarm(function () {
      fetchPlayManifest().then(function (man) {
        if (!man || !man.bundled || !man.worker) return;
        var wurl = root + man.worker;
        var pUa = (navigator && navigator.userAgent) ? String(navigator.userAgent).toLowerCase() : '';
        var pPlat = (navigator && navigator.userAgentData && navigator.userAgentData.platform)
          ? String(navigator.userAgentData.platform).toLowerCase()
          : ((navigator && navigator.platform) ? String(navigator.platform).toLowerCase() : '');
        var pTarget = (pPlat.indexOf('mac') >= 0 || /macintosh|mac os x|iphone|ipad|ipod/.test(pUa)) ? 'macos'
          : ((pPlat.indexOf('win') >= 0 || /windows/.test(pUa)) ? 'windows' : 'linux');
        var pArch = pTarget === 'macos' ? 'aarch64'
          : (pTarget === 'windows' ? 'x86_64'
            : ((/aarch64|arm64|armv8|armv9/.test(pUa) || /aarch64|arm64|arm/.test(pPlat)) ? 'aarch64' : 'x86_64'));
        var msg = { type: 'prewarm', baseUrl: '', target: pTarget, arch: pArch };
        try {
          var port = connectSnippetPort(wurl);
          port.postMessage(msg);
        } catch (_) {}
      }).catch(function () {});
    });
  }
  }

  function initPage() {
    root = document.body.getAttribute('data-root') || '';
    isPlayPage = !!document.querySelector('.play-shell');
    initChromeAndSearch();
    initPageContent();
  }

  // Same-origin soft navigation: keeps this window, SharedWorker/Worker, search index,
  // and page cache alive across bench -> book -> play -> search -> mod navigations.
  var pageCache = new Map();
  var inflightPages = {};
  var PAGE_CACHE_MAX = 32;
  var navSeq = 0;
  var playScriptPromise = null;
  var currentNavKey = window.location.pathname + window.location.search;

  function canSoftNav(url) {
    if (window.location.protocol !== 'http:' && window.location.protocol !== 'https:') return false;
    if (url.origin !== window.location.origin) return false;
    var p = url.pathname || '';
    return p.slice(-5) === '.html' || p.slice(-1) === '/';
  }

  function pageCacheKey(url) {
    return url.pathname + url.search;
  }

  function fetchPageHtml(url) {
    var key = pageCacheKey(url);
    if (pageCache.has(key)) return Promise.resolve(pageCache.get(key));
    if (inflightPages[key]) return inflightPages[key];
    var p = fetch(url.href, { credentials: 'same-origin' }).then(function (r) {
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.text();
    }).then(function (html) {
      delete inflightPages[key];
      if (pageCache.size >= PAGE_CACHE_MAX) {
        var firstKey = pageCache.keys().next().value;
        if (firstKey !== undefined) pageCache.delete(firstKey);
      }
      pageCache.set(key, html);
      return html;
    }, function (err) {
      delete inflightPages[key];
      throw err;
    });
    inflightPages[key] = p;
    return p;
  }

  function ensurePlayScript(parsedDoc, baseUrl) {
    if (typeof window.__scMountPlay === 'function') return Promise.resolve();
    if (playScriptPromise) return playScriptPromise;
    var sc = parsedDoc.querySelector('script[src*="play.js"]');
    var rawSrc = sc ? sc.getAttribute('src') : 'play.js';
    var absSrc = new URL(rawSrc, baseUrl.href).href;
    playScriptPromise = new Promise(function (resolve, reject) {
      var el = document.createElement('script');
      el.src = absSrc;
      el.onload = function () { resolve(); };
      el.onerror = function (err) { playScriptPromise = null; reject(err); };
      document.body.appendChild(el);
    });
    return playScriptPromise;
  }

  function teardownPage() {
    closeCmd();
    if (activeDrawer) {
      activeDrawer.classList.remove('open');
      if (activeDrawerBackdrop) activeDrawerBackdrop.hidden = true;
    }
    if (activeLspObserver) {
      try { activeLspObserver.disconnect(); } catch (_) {}
      activeLspObserver = null;
    }
    snippetLspQueue = [];
    snippetLspPending = {};
    snippetLspBusy = false;
    snippetPending = {};
    snippetExecActive = 0;
    if (typeof window.__scUnmountPlay === 'function') {
      try { window.__scUnmountPlay(); } catch (_) {}
    }
  }

  function instantScrollTo(y) {
    try {
      window.scrollTo({ top: y, left: 0, behavior: 'instant' });
    } catch (_) {
      window.scrollTo(0, y);
    }
  }

  function scrollToHashOrTop(hash, mode, restoreY) {
    if (hash && hash.length > 1) {
      var id = hash.slice(1);
      try { id = decodeURIComponent(id); } catch (_) {}
      var tgt = document.getElementById(id);
      if (tgt && tgt.scrollIntoView) {
        tgt.scrollIntoView({ behavior: 'instant' });
        return;
      }
    }
    if (mode === 'pop' && typeof restoreY === 'number') {
      instantScrollTo(restoreY);
    } else {
      instantScrollTo(0);
    }
  }

  function softNavigate(rawHref, mode, restoreScrollY) {
    var targetUrl;
    try { targetUrl = new URL(rawHref, window.location.href); } catch (_) {
      window.location.href = rawHref;
      return;
    }
    if (!canSoftNav(targetUrl)) {
      window.location.href = targetUrl.href;
      return;
    }
    var nextKey = pageCacheKey(targetUrl);
    if (nextKey === currentNavKey) {
      if (mode === 'push' && targetUrl.hash !== window.location.hash) {
        history.pushState({ scSoftNav: true, scrollY: window.scrollY || 0 }, '', targetUrl.href);
      }
      if (targetUrl.hash) scrollToHashOrTop(targetUrl.hash, mode, restoreScrollY);
      return;
    }
    if (mode === 'push') {
      try {
        history.replaceState({ scSoftNav: true, scrollY: window.scrollY || 0 }, '');
      } catch (_) {}
    }
    var seq = ++navSeq;
    fetchPageHtml(targetUrl).then(function (html) {
      if (seq !== navSeq) return;
      var parsed = new DOMParser().parseFromString(html, 'text/html');
      if (!parsed || !parsed.body || !parsed.body.querySelector('header.mast')) {
        window.location.href = targetUrl.href;
        return;
      }
      teardownPage();
      if (mode === 'push') {
        history.pushState({ scSoftNav: true, scrollY: 0 }, '', targetUrl.href);
      }
      currentNavKey = nextKey;
      document.title = parsed.title || document.title;
      var nextRoot = parsed.body.getAttribute('data-root') || '';
      document.body.setAttribute('data-root', nextRoot);

      var cur = document.body.firstChild;
      while (cur) {
        var nxt = cur.nextSibling;
        if (cur !== cmdBackdrop && cur.nodeName !== 'SCRIPT') {
          document.body.removeChild(cur);
        }
        cur = nxt;
      }
      var incoming = parsed.body.firstChild;
      while (incoming) {
        var incNext = incoming.nextSibling;
        if (incoming.nodeName !== 'SCRIPT') {
          document.body.insertBefore(document.importNode(incoming, true), cmdBackdrop);
        }
        incoming = incNext;
      }

      initPage();
      if (isPlayPage) {
        if (typeof window.__scMountPlay === 'function') {
          window.__scMountPlay();
        } else {
          ensurePlayScript(parsed, targetUrl).then(function () {
            if (seq === navSeq && typeof window.__scMountPlay === 'function' && !window.__scPlayMounted) {
              window.__scMountPlay();
            }
          }).catch(function () {
            if (seq === navSeq) window.location.href = targetUrl.href;
          });
        }
      }
      scrollToHashOrTop(targetUrl.hash, mode, restoreScrollY);
    }).catch(function () {
      if (seq === navSeq) window.location.href = targetUrl.href;
    });
  }

  function navigateTo(rawHref) {
    softNavigate(rawHref, 'push', 0);
  }

  if (window.location.protocol === 'http:' || window.location.protocol === 'https:') {
    try {
      history.replaceState({ scSoftNav: true, scrollY: window.scrollY || 0 }, '');
    } catch (_) {}

    document.addEventListener('pointerdown', function (ev) {
      if (ev.button !== 0 || ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
      var a = ev.target && ev.target.closest ? ev.target.closest('a[href]') : null;
      if (!a || a.target && a.target !== '_self' || a.hasAttribute('download')) return;
      try {
        var u = new URL(a.href, window.location.href);
        if (canSoftNav(u) && pageCacheKey(u) !== currentNavKey) {
          fetchPageHtml(u).catch(function () {});
        }
      } catch (_) {}
    }, { passive: true });

    document.addEventListener('click', function (ev) {
      if (ev.defaultPrevented || ev.button !== 0 || ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.altKey) return;
      var a = ev.target && ev.target.closest ? ev.target.closest('a[href]') : null;
      if (!a || (a.target && a.target !== '_self') || a.hasAttribute('download')) return;
      var raw = a.getAttribute('href') || '';
      if (!raw || raw.charAt(0) === '#' || raw.indexOf('javascript:') === 0 || raw.indexOf('mailto:') === 0) return;
      var u;
      try { u = new URL(a.href, window.location.href); } catch (_) { return; }
      if (!canSoftNav(u)) return;
      if (pageCacheKey(u) === currentNavKey) return;
      ev.preventDefault();
      softNavigate(u.href, 'push', 0);
    });

    window.addEventListener('popstate', function (ev) {
      var nextKey = window.location.pathname + window.location.search;
      if (nextKey === currentNavKey) return;
      var y = ev.state && typeof ev.state.scrollY === 'number' ? ev.state.scrollY : 0;
      softNavigate(window.location.href, 'pop', y);
    });
  }

  initPage();
})();
)";
}
