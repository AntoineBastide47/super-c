#!/usr/bin/env python3
"""Select the `@test` functions relevant to a secondary CI lane (`compare`, `wasm-target`, `wasm-test`).

Every primary target lane (`linux`, `linux_arm64`, `macos`, `windows`) runs the full test suite.
Secondary Linux lanes only vary specific environment variables (`SC_TEST_CC`, `SC_CTARGET_CLANG`,
`WASI_SDK_PATH`, `SC_TEST_TARGET=wasm`, `SC_TEST_SUPERC=ci/wasm-superc.sh`). Re-running tests that
cannot observe those variables duplicates work `linux-test` already ran on the same host and binaries.

This script lexes `tests/**/*.spc` (handling comments, strings, char literals, and `M"(...)"`
matchertext literals so brace depth is exact), builds the cross-file call graph, starts from the
functions that directly read a lane's environment variables, and prints every reachable `@test`
full name (one per line, for `super-c test --test-filter-file=...`).
"""

import glob
import os
import sys

MATCHER_CLOSE = {"(": ")", "[": "]", "{": "}"}

# Method names on stdlib/common containers that never refer to test-harness methods.
IGNORE_METHODS = frozenset(
    {
        "new",
        "len",
        "push",
        "pop",
        "at",
        "at_const",
        "set",
        "get",
        "as_str",
        "as_ptr",
        "ptr",
        "cstr",
        "clone",
        "free",
        "drop",
        "unwrap",
        "unwrap_or",
        "is_ok",
        "is_err",
        "is_some",
        "is_none",
        "ok",
        "show",
        "dir",
        "mkfile",
        "copyfile",
        "out_has",
        "contains",
        "starts_with",
        "ends_with",
        "find",
        "find_byte",
        "slice",
        "trim",
        "lines",
        "push_str",
        "push_byte",
        "push_string",
        "format_into",
        "clear",
        "replace",
        "eq_str",
        "cmp",
        "byte_at",
        "next",
        "text",
        "sort",
        "sort_by",
        "retain",
        "remove",
        "insert",
        "has",
    }
)

LANE_ENV_SEEDS = {
    "compare": frozenset(
        {
            "SC_TEST_CC",
            "SC_CTARGET_CLANG",
            "SC_CTARGET_REQUIRE",
            "WASI_SDK_PATH",
            "WASI_SYSROOT",
        }
    ),
    "wasm-target": frozenset(
        {
            "SC_TEST_TARGET",
            "SC_SIMD_LANE",
            "WASI_SDK_PATH",
            "WASI_SYSROOT",
        }
    ),
    "wasm-test": frozenset(
        {
            "SC_TEST_SUPERC",
            "SUPERC",
            "WASI_SDK_PATH",
            "WASI_SYSROOT",
        }
    ),
}

# In `compare`, `tests::harness::build_script(d, bin, c)` and `compile_and_run_in(src, c, env)` only
# call `cli::cc_tree_link` when `c == true` (`compile_and_run_c`). Callers that hardcode `c = false`
# (`compile_and_run_env`, `ExitBatch::run`) never invoke the C compiler.
COMPARE_NON_CC_WRAPPERS = frozenset(
    {
        ("tests::harness", None, "compile_and_run_env"),
        ("tests::harness", "ExitBatch", "run"),
    }
)

# In `wasm-test`, ci/wasm-superc.sh runs only transpile-class invocations (`build --emit-c *.spc`,
# `fmt`, `lint`, and `--transpiler=...` passed by `diff_build_in` when `cli::on_wasm()` is true)
# inside wasmtime; plain `build` / `build --lib` / `release` / `run` / `lsp` / `tool-server`
# immediately `exec "$NATIVE"`. Functions listed here only invoke native-fallback subcommands and
# already run identically in `linux-test`.
WASM_TEST_NATIVE_ONLY_TESTS = frozenset(
    {
        "tests::api::api_sdk_test::the_sdk_examples_build_and_run",
        "tests::api::api_sdk_test::the_sdk_examples_check_unmodified",
        "tests::api::api_c_abi_test::a_c_client_uses_libsuperc",
        "tests::api::api_session_test::serves_the_facade_of_a_vendored_compiler",
    }
)


def tokenize(src):
    """Lex Super-C source into `(kind, text)` tokens (`IDENT`, `STR`, `PUNCT`, `AT`)."""
    tokens = []
    n = len(src)
    i = 0
    while i < n:
        c = src[i]
        # Whitespace
        if c in " \t\r\n":
            i += 1
            continue
        # Line comment
        if c == "/" and i + 1 < n and src[i + 1] == "/":
            nl = src.find("\n", i + 2)
            i = n if nl < 0 else nl + 1
            continue
        # Block comment (supports nesting)
        if c == "/" and i + 1 < n and src[i + 1] == "*":
            depth = 1
            i += 2
            while i + 1 < n and depth > 0:
                if src[i] == "/" and src[i + 1] == "*":
                    depth += 1
                    i += 2
                elif src[i] == "*" and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        # Matchertext literal: M"<openers>...<closers>"
        if c == "M" and i + 1 < n and src[i + 1] == '"':
            j = i + 2
            openers = []
            while j < n and src[j] in MATCHER_CLOSE:
                openers.append(src[j])
                j += 1
            if openers:
                closers = "".join(MATCHER_CLOSE[ch] for ch in reversed(openers))
                # Track balanced outermost opener/closer pair
                stack = []
                start = j
                while j < n:
                    ch = src[j]
                    if not stack and src.startswith(closers, j) and j + len(closers) < n and src[j + len(closers)] == '"':
                        tokens.append(("STR", src[start:j]))
                        j += len(closers) + 1
                        break
                    if ch in MATCHER_CLOSE:
                        stack.append(MATCHER_CLOSE[ch])
                    elif stack and ch == stack[-1]:
                        stack.pop()
                    j += 1
                else:
                    tokens.append(("STR", src[start:n]))
                i = j
                continue
        # Byte or regular string literal
        if c == '"' or (c == "b" and i + 1 < n and src[i + 1] == '"'):
            if c == "b":
                i += 1
            j = i + 1
            chars = []
            while j < n:
                ch = src[j]
                if ch == "\\":
                    if j + 1 < n:
                        chars.append(src[j + 1])
                        j += 2
                    else:
                        j += 1
                elif ch == '"':
                    j += 1
                    break
                else:
                    chars.append(ch)
                    j += 1
            tokens.append(("STR", "".join(chars)))
            i = j
            continue
        # Char literal or lifetime `'a`
        if c == "'" or (c == "b" and i + 1 < n and src[i + 1] == "'"):
            is_byte = c == "b"
            start_q = i + 1 if is_byte else i
            if start_q + 1 < n and src[start_q + 1] == "\\":
                # Escaped char literal `'\\'` or `'\xNN'`
                end_q = src.find("'", start_q + 3)
                if end_q >= 0 and end_q - start_q <= 8:
                    i = end_q + 1
                    continue
            elif start_q + 2 < n and src[start_q + 2] == "'":
                i = start_q + 3
                continue
            # Otherwise lifetime token `'ident`
            i = start_q + 1
            while i < n and (src[i].isalnum() or src[i] == "_"):
                i += 1
            continue
        # Identifier
        if c.isalpha() or c == "_":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            tokens.append(("IDENT", src[i:j]))
            i = j
            continue
        # Numbers (skip)
        if c.isdigit():
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            i = j
            continue
        # Two-char punctuation `::`
        if c == ":" and i + 1 < n and src[i + 1] == ":":
            tokens.append(("PUNCT", "::"))
            i += 2
            continue
        if c == "@":
            tokens.append(("AT", "@"))
            i += 1
            continue
        tokens.append(("PUNCT", c))
        i += 1
    return tokens


def parse_file(path):
    """Return `(imports_dict, functions_list)` for one `.spc` file.

    Each function entry is `(mod, owner, name, is_test, strs, meth_calls, qual_calls, bare_calls)`.
    """
    mod = os.path.splitext(path)[0].replace(os.sep, "::")
    with open(path, encoding="utf-8") as fh:
        toks = tokenize(fh.read())

    n = len(toks)
    imports = {}  # alias -> target_mod (or "*" -> list of wildcard target_mods)
    wildcards = []
    fns = []

    def skip_balanced(idx, open_ch, close_ch):
        depth = 0
        while idx < n:
            k, t = toks[idx]
            if k == "PUNCT":
                if t == open_ch:
                    depth += 1
                elif t == close_ch:
                    depth -= 1
                    if depth == 0:
                        return idx + 1
            idx += 1
        return idx

    def collect_body(start_brace):
        """Scan `{ ... }` returning `(end_idx, strs, meth_calls, qual_calls, bare_calls)`."""
        end_idx = skip_balanced(start_brace, "{", "}")
        strs = set()
        meths = set()
        quals = set()
        bares = set()
        i = start_brace + 1
        limit = end_idx - 1
        while i < limit:
            k, t = toks[i]
            if k == "STR":
                strs.add(t)
                i += 1
                continue
            if k == "IDENT":
                # Check what follows (optionally `::<...>`) to detect a call `(`
                j = i + 1
                if j < limit and toks[j] == ("PUNCT", "::") and j + 1 < limit and toks[j + 1] == ("PUNCT", "<"):
                    # Generic call `foo::<T>(...)`
                    j = skip_balanced(j + 1, "<", ">")
                is_call = j < limit and toks[j] == ("PUNCT", "(")
                prev = toks[i - 1] if i > start_brace else None
                if is_call:
                    if prev == ("PUNCT", "."):
                        if t not in IGNORE_METHODS:
                            meths.add(t)
                    elif prev == ("PUNCT", "::") and i >= 2 and toks[i - 2][0] == "IDENT":
                        quals.add((toks[i - 2][1], t))
                    else:
                        bares.add(t)
                else:
                    # Also capture function-pointer references (e.g. `foo::bar` passed as callback)
                    if prev == ("PUNCT", "::") and i >= 2 and toks[i - 2][0] == "IDENT":
                        quals.add((toks[i - 2][1], t))
            i += 1
        return end_idx, strs, meths, quals, bares

    def parse_block(start_idx, end_idx, owner):
        i = start_idx
        pending_test = False
        while i < end_idx:
            k, t = toks[i]
            if k == "AT":
                # Attribute `@name` or `@name(...)`
                if i + 1 < end_idx and toks[i + 1] == ("IDENT", "test"):
                    pending_test = True
                i += 2
                if i < end_idx and toks[i] == ("PUNCT", "("):
                    i = skip_balanced(i, "(", ")")
                continue
            if owner is None and k == "IDENT" and t == "import":
                pending_test = False
                i += 1
                parts = []
                while i < end_idx and toks[i][0] == "IDENT":
                    parts.append(toks[i][1])
                    i += 1
                    if i < end_idx and toks[i] == ("PUNCT", "::"):
                        i += 1
                    else:
                        break
                target = "::".join(parts)
                alias = parts[-1] if parts else ""
                if i < end_idx and toks[i] == ("IDENT", "as"):
                    i += 1
                    if i < end_idx and toks[i] == ("PUNCT", "*"):
                        wildcards.append(target)
                        i += 1
                    elif i < end_idx and toks[i][0] == "IDENT":
                        alias = toks[i][1]
                        imports[alias] = target
                        i += 1
                elif alias:
                    imports[alias] = target
                while i < end_idx and toks[i] != ("PUNCT", ";"):
                    i += 1
                i += 1
                continue
            if owner is None and k == "IDENT" and t == "extend":
                pending_test = False
                i += 1
                # Optional generic params `extend<...>`
                if i < end_idx and toks[i] == ("PUNCT", "<"):
                    i = skip_balanced(i, "<", ">")
                ext_type = toks[i][1] if i < end_idx and toks[i][0] == "IDENT" else "_"
                while i < end_idx and toks[i] != ("PUNCT", "{"):
                    i += 1
                if i < end_idx:
                    block_end = skip_balanced(i, "{", "}")
                    parse_block(i + 1, block_end - 1, ext_type)
                    i = block_end
                continue
            # Function declaration (skip qualifiers `pub`, `pub(package)`, `const`, `unsafe`, `async`)
            if k == "IDENT" and t in ("pub", "const", "unsafe", "async"):
                i += 1
                if t == "pub" and i < end_idx and toks[i] == ("PUNCT", "("):
                    i = skip_balanced(i, "(", ")")
                continue
            if k == "IDENT" and t == "fn" and i + 1 < end_idx and toks[i + 1][0] == "IDENT":
                fname = toks[i + 1][1]
                is_t = pending_test
                pending_test = False
                i += 2
                # Skip signature until `{` or `;`
                while i < end_idx and toks[i] not in (("PUNCT", "{"), ("PUNCT", ";")):
                    if toks[i] == ("PUNCT", "("):
                        i = skip_balanced(i, "(", ")")
                    elif toks[i] == ("PUNCT", "<"):
                        i = skip_balanced(i, "<", ">")
                    else:
                        i += 1
                if i < end_idx and toks[i] == ("PUNCT", "{"):
                    end_b, strs, meths, quals, bares = collect_body(i)
                    fns.append((mod, owner, fname, is_t, strs, meths, quals, bares))
                    i = end_b
                else:
                    i += 1
                continue
            # Skip any other top-level item (`struct`, `enum`, `const X = ...`, `extern`, etc.)
            pending_test = False
            if toks[i] == ("PUNCT", "{"):
                i = skip_balanced(i, "{", "}")
            elif toks[i] == ("PUNCT", "("):
                i = skip_balanced(i, "(", ")")
            else:
                i += 1

    parse_block(0, n, None)
    return (imports, wildcards), fns


def select_lane_tests(lane):
    seeds = LANE_ENV_SEEDS[lane]
    all_fns = []
    file_imports = {}

    for path in sorted(glob.glob("tests/**/*.spc", recursive=True)):
        mod = os.path.splitext(path)[0].replace(os.sep, "::")
        imps, fns = parse_file(path)
        file_imports[mod] = imps
        all_fns.extend(fns)

    mod_fn_idx = {}
    meth_idx = {}
    for idx, (mod, owner, fname, _is_t, _s, _m, _q, _b) in enumerate(all_fns):
        if owner is None:
            mod_fn_idx[(mod, fname)] = idx
        else:
            meth_idx.setdefault(fname, []).append(idx)

    # Transitive imports per module so `.method()` calls only resolve to methods in reachable modules.
    trans_imports = {}
    for mod in file_imports:
        seen = {mod}
        stack = [mod]
        while stack:
            m = stack.pop()
            imps, wildcards = file_imports.get(m, ({}, []))
            for tgt in list(imps.values()) + list(wildcards):
                if tgt not in seen and tgt in file_imports:
                    seen.add(tgt)
                    stack.append(tgt)
        trans_imports[mod] = seen

    rev = [set() for _ in all_fns]
    for caller, (mod, owner, _fname, _is_t, _strs, meths, quals, bares) in enumerate(all_fns):
        imps, wildcards = file_imports[mod]
        allowed_mods = trans_imports[mod]
        for mname in meths:
            for cidx in meth_idx.get(mname, ()):
                if all_fns[cidx][0] in allowed_mods:
                    rev[cidx].add(caller)
        for alias, fn in quals:
            tgt = imps.get(alias)
            if tgt and (tgt, fn) in mod_fn_idx:
                rev[mod_fn_idx[(tgt, fn)]].add(caller)
            # Also match `Type::assoc_fn(...)` in the same module or imported module
            if fn in meth_idx and fn not in IGNORE_METHODS:
                for cidx in meth_idx[fn]:
                    if all_fns[cidx][0] == mod or (tgt and all_fns[cidx][0] == tgt):
                        rev[cidx].add(caller)
        for fn in bares:
            if (mod, fn) in mod_fn_idx:
                rev[mod_fn_idx[(mod, fn)]].add(caller)
            for wmod in wildcards:
                if (wmod, fn) in mod_fn_idx:
                    rev[mod_fn_idx[(wmod, fn)]].add(caller)
            # Inside an `extend` block, methods may also call sibling methods via `Self::foo` or bare `foo`
            if owner is not None and fn in meth_idx:
                for cidx in meth_idx[fn]:
                    if all_fns[cidx][0] == mod and all_fns[cidx][1] == owner:
                        rev[cidx].add(caller)

    reached = set()
    queue = []
    for idx, (_mod, _owner, _fname, _is_t, strs, _m, _q, _b) in enumerate(all_fns):
        if strs & seeds:
            reached.add(idx)
            queue.append(idx)

    while queue:
        cur = queue.pop()
        for caller in rev[cur]:
            if caller in reached:
                continue
            if lane == "compare":
                cm, co, cf = all_fns[caller][0], all_fns[caller][1], all_fns[caller][2]
                if (cm, co, cf) in COMPARE_NON_CC_WRAPPERS:
                    continue
            reached.add(caller)
            queue.append(caller)

    out = []
    for idx in reached:
        mod, owner, fname, is_t, _s, _m, _q, _b = all_fns[idx]
        if not is_t:
            continue
        full = f"{mod}::{owner}::{fname}" if owner is not None else f"{mod}::{fname}"
        if lane == "wasm-test" and full in WASM_TEST_NATIVE_ONLY_TESTS:
            continue
        out.append(full)
    out.sort()
    return out


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in LANE_ENV_SEEDS:
        sys.stderr.write(f"usage: {sys.argv[0]} <{'|'.join(sorted(LANE_ENV_SEEDS))}> [out_file]\n")
        sys.exit(2)
    lane = sys.argv[1]
    tests = select_lane_tests(lane)
    if not tests:
        sys.stderr.write(f"lane_tests.py: selected 0 tests for lane '{lane}'\n")
        sys.exit(1)
    body = f"# ci/lane_tests.py {lane}: {len(tests)} tests\n" + "\n".join(tests) + "\n"
    if len(sys.argv) >= 3:
        with open(sys.argv[2], "w", encoding="utf-8", newline="\n") as fh:
            fh.write(body)
        sys.stderr.write(f"lane_tests.py: {lane}: {len(tests)} tests -> {sys.argv[2]}\n")
    else:
        sys.stdout.write(body)


if __name__ == "__main__":
    main()
