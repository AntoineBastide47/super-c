// LSP support for standalone textual LIR (`.lir`): parse/verify diagnostics and semantic tokens.
// Delegates parsing and verification to `lir::parse` and `lir::verify` so editor diagnostics match
// `super-c lir --verify-only`, and classifies LIR syntax into the server's semantic token legend.
import lir::ir as lir;
import lir::parse as lparse;
import lir::verify as lverify;
import lsp::features as feat;
import lsp::text as text;

/// Diagnostic produced for a `.lir` document with byte range, stable code, and message.
pub(package) struct LirDiag {
    pub(package) start: u32,
    pub(package) len: u32,
    pub(package) code: str<'static>,
    pub(package) msg: String,
}

const TOK_TYPE: i32 = 1;
const TOK_PARAM: i32 = 6;
const TOK_VAR: i32 = 7;
const TOK_FN: i32 = 9;
const TOK_KEYWORD: i32 = 11;
const MOD_DECL: u32 = 1;

const fn is_digit(b: u8) bool {
    return b >= b'0' && b <= b'9';
}

const fn is_word_start(b: u8) bool {
    return b >= b'a' && b <= b'z' || b >= b'A' && b <= b'Z' || b == b'_';
}

const fn is_word_byte(b: u8) bool {
    return is_word_start(b) || is_digit(b);
}

const fn is_sym_byte(b: u8) bool {
    return is_word_byte(b) || b == b'.' || b == b'$';
}

const fn all_digits(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    for i in 0..s.len() {
        if !is_digit(s[i]) {
            return false;
        }
    }
    return true;
}

const fn is_scalar_type(w: str) bool {
    return w == "i8" || w == "i16" || w == "i32" || w == "i64" || w == "i128" || w == "u8" || w == "u16" || w == "u32" || w == "u64" || w == "u128" || w == "f32" || w == "f64" || w == "ptr" || w == "void" || w == "bool";
}

const fn is_lir_type(w: str) bool {
    if is_scalar_type(w) {
        return true;
    }
    if w.len() >= 4 && w[0] == b'v' && is_digit(w[1]) {
        let mut k: usize = 1;
        while k < w.len() && is_digit(w[k]) {
            k += 1;
        }
        return k < w.len() && is_scalar_type(w.slice(k, w.len()));
    }
    return false;
}

const fn is_block_label(w: str) bool {
    if w.len() >= 2 && w[0] == b'b' && all_digits(w.slice(1, w.len())) {
        return true;
    }
    return w.len() >= 3 && w[0] == b'b' && w[1] == b'b' && all_digits(w.slice(2, w.len()));
}

const fn is_ssa_val(w: str) bool {
    return w.len() >= 2 && w[0] == b'v' && all_digits(w.slice(1, w.len()));
}

const fn is_param_ref(w: str) bool {
    return w.len() >= 2 && w[0] == b'p' && all_digits(w.slice(1, w.len()));
}

const fn is_lir_keyword(w: str) bool {
    return w == "lir" || w == "sym" || w == "summary" || w == "fn" || w == "data" || w == "sig" || w == "file" || w == "range" || w == "rel" || w == "retseed" || w == "ref" || w == "total" || w == "noalias" || w == "readonly" || w == "nonnull" || w == "cold" || w == "align" || w == "global" || w == "local" || w == "ext" || w == "iconst" || w == "fconst" || w == "vconst" || w == "call" || w == "icall" || w == "tailcall" || w == "ret" || w == "br" || w == "cbr" || w == "jmp" || w == "switch" || w == "load" || w == "store" || w == "memcpy" || w == "memset" || w == "alloca" || w == "slot" || w == "addr" || w == "ptradd" || w == "gep" || w == "add" || w == "addo" || w == "sub" || w == "subo" || w == "mul" || w == "mulo" || w == "div" || w == "sdiv" || w == "udiv" || w == "rem" || w == "srem" || w == "urem" || w == "and" || w == "or" || w == "xor" || w == "shl" || w == "shr" || w == "ashr" || w == "lshr" || w == "neg" || w == "not" || w == "fadd" || w == "fsub" || w == "fmul" || w == "fdiv" || w == "fneg" || w == "fma" || w == "icmp" || w == "fcmp" || w == "phi" || w == "cast" || w == "zext" || w == "sext" || w == "trunc" || w == "bitcast" || w == "itof" || w == "ftoi" || w == "fext" || w == "ftrunc" || w == "mov" || w == "select" || w == "splat" || w == "vop" || w == "extract" || w == "insert" || w == "shuffle" || w == "panic" || w == "assume" || w == "trap" || w == "fence" || w == "atomic" || w == "asm" || w == "unreachable";
}

// Parse leading `<line>:<col>: ` prefix emitted by `lir::parse::parse`.
const fn parse_line_col(err: str, line_out: &mut u32, col_out: &mut u32, msg_start: &mut usize) bool {
    let mut i: usize = 0;
    let mut ln: u64 = 0;
    while i < err.len() && is_digit(err[i]) {
        ln = ln * 10 + (err[i] - b'0') as u64;
        i += 1;
    }
    if i == 0 || i >= err.len() || err[i] != b':' {
        return false;
    }
    i += 1;
    let cs = i;
    let mut col: u64 = 0;
    while i < err.len() && is_digit(err[i]) {
        col = col * 10 + (err[i] - b'0') as u64;
        i += 1;
    }
    if i == cs || i >= err.len() || err[i] != b':' {
        return false;
    }
    i += 1;
    if i < err.len() && err[i] == b' ' {
        i += 1;
    }
    *line_out = if ln > 0 {
        (ln - 1) as u32
    } else {
        0
    };
    *col_out = if col > 0 {
        (col - 1) as u32
    } else {
        0
    };
    *msg_start = i;
    return true;
}

const fn line_end_from(src: str, pos: usize) usize {
    let mut e = pos;
    while e < src.len() && src[e] != b'\n' && src[e] != b'\r' {
        e += 1;
    }
    return e;
}

// Find byte span of `fn @<name>` (or `summary @<name>`) to anchor verifier diagnostics.
fn find_decl_span(src: str, prefix: str, name: str) (u32, u32) {
    let mut pat = String::with_capacity(prefix.len() + name.len() + 2);
    pat.push_str(prefix);
    pat.push_byte(b'@');
    pat.push_str(name);
    let mut i: usize = 0;
    while i < src.len() {
        let le = line_end_from(src, i);
        let line = src.slice(i, le);
        if line.starts_with(&pat) {
            let after = pat.len();
            if after == line.len() || line[after] == b' ' || line[after] == b'\t' {
                return (i as u32, pat.len() as u32);
            }
        }
        i = if le < src.len() {
            le + 1
        } else {
            src.len()
        };
    }
    let e0 = line_end_from(src, 0);
    return (0u32, e0 as u32);
}

/// Parse and verify standalone LIR text `src`, returning editor diagnostics (empty when valid).
pub(package) fn diagnostics(src: str) Vector<LirDiag> {
    let mut out = Vector::<LirDiag>::new();
    let mut err = String::new();
    let parsed = lparse::parse(src, &mut err);
    if parsed.is_none() {
        let ls = text::line_starts(src);
        let mut ln: u32 = 0;
        let mut col: u32 = 0;
        let mut ms: usize = 0;
        let mut start: u32 = 0;
        let mut dlen: u32 = line_end_from(src, 0) as u32;
        let mut msg = err.clone();
        if parse_line_col(&err, &mut ln, &mut col, &mut ms) {
            start = text::pos_to_offset(src, &ls, ln, col);
            let le = line_end_from(src, start as usize);
            dlen = if le > start as usize {
                (le - start as usize) as u32
            } else if src.len() > start as usize {
                1
            } else {
                0
            };
            msg = String::from_str(err.as_str().slice(ms, err.len()));
        }
        out.push(LirDiag { start: start, len: dlen, code: "lir-parse", msg: msg });
        return out;
    }
    let pkg = parsed.unwrap();
    let mut v = lverify::Verifier::new();
    if !v.check_ext_summaries(&pkg) {
        let (st, ln) = find_decl_span(src, "summary ", "");
        out.push(LirDiag { start: st, len: ln, code: "lir-verify", msg: v.err.clone() });
        return out;
    }
    for i in 0..pkg.syms.len() {
        let y = pkg.syms[i];
        if y.kind != lir::SK_FUNC || y.def == lir::NONE {
            continue;
        }
        let name = pkg.spell(y.name);
        let b = &pkg.bodies[y.def as usize];
        if !v.check(&pkg, name, b) || !v.check_calls(&pkg, name, b) {
            let (st, ln) = find_decl_span(src, "fn ", name);
            out.push(LirDiag { start: st, len: ln, code: "lir-verify", msg: v.err.clone() });
            return out;
        }
    }
    return out;
}

// Classify one line of LIR text into sorted semantic tokens for `textDocument/semanticTokens/*`.
fn scan_lir_line(src: str, ls: usize, le: usize, out: &mut Vector<feat::Tok>) {
    let mut i = ls;
    let mut is_decl_hdr = false;
    let mut in_block_params = false;
    // Check if the line starts with `fn `, `data `, `sym `, or `b<N>(`.
    while i < le && (src[i] == b' ' || src[i] == b'\t') {
        i += 1;
    }
    if i >= le || src[i] == b';' {
        return;
    }
    let line_first = i;
    if src.slice(i, le).starts_with("fn ") || src.slice(i, le).starts_with("data ") || src.slice(i, le).starts_with(
        "sym ",
    ) {
        is_decl_hdr = true;
    }
    // Check for `=` before any `;` or `"` to distinguish SSA definitions on the LHS.
    let mut eq_pos: usize = le;
    {
        let mut k = i;
        let mut in_s = false;
        while k < le {
            let c = src[k];
            if c == b'"' && (k == ls || src[k - 1] != b'\\') {
                in_s = !in_s;
            } else if !in_s {
                if c == b';' {
                    break;
                }
                if c == b'=' && (k + 1 >= le || src[k + 1] != b'=') && (k == ls || src[k - 1] != b'!' && src[k - 1] != b'<' && src[k - 1] != b'>') {
                    eq_pos = k;
                    break;
                }
            }
            k += 1;
        }
    }
    let mut is_block_hdr = false;
    if src[i] == b'b' {
        let mut k = i;
        while k < le && is_word_byte(src[k]) {
            k += 1;
        }
        if is_block_label(src.slice(i, k)) && k < le && (src[k] == b':' || src[k] == b'(') {
            is_block_hdr = true;
        }
    }
    while i < le {
        let c = src[i];
        if c == b';' {
            break;
        }
        if c == b'!' && i > ls && src[i - 1] == b' ' {
            break;
        }
        if c == b'"' {
            i += 1;
            while i < le {
                if src[i] == b'\\' && i + 1 < le {
                    i += 2;
                } else if src[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if c == b'(' && is_block_hdr {
            in_block_params = true;
            i += 1;
            continue;
        }
        if c == b')' && in_block_params {
            in_block_params = false;
            i += 1;
            continue;
        }
        if c == b'@' {
            let s = i;
            i += 1;
            while i < le && is_sym_byte(src[i]) {
                i += 1;
            }
            if i > s + 1 {
                let mods = if is_decl_hdr {
                    MOD_DECL
                } else {
                    0u32
                };
                out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_FN, mods: mods });
            }
            continue;
        }
        if c == b'%' {
            let s = i;
            i += 1;
            while i < le && is_word_byte(src[i]) {
                i += 1;
            }
            if i > s + 1 {
                let mods = if s < eq_pos && eq_pos < le {
                    MOD_DECL
                } else {
                    0u32
                };
                out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_VAR, mods: mods });
            }
            continue;
        }
        if is_word_start(c) {
            let s = i;
            i += 1;
            while i < le && is_word_byte(src[i]) {
                i += 1;
            }
            let w = src.slice(s, i);
            if is_lir_keyword(w) {
                out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_KEYWORD, mods: 0 });
            } else if is_lir_type(w) {
                out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_TYPE, mods: 0 });
            } else if is_block_label(w) {
                let mods = if s == line_first && is_block_hdr {
                    MOD_DECL
                } else {
                    0u32
                };
                out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_TYPE, mods: mods });
            } else if is_param_ref(w) {
                out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_PARAM, mods: 0 });
            } else if is_ssa_val(w) {
                if in_block_params {
                    out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_PARAM, mods: MOD_DECL });
                } else {
                    let mods = if s < eq_pos && eq_pos < le {
                        MOD_DECL
                    } else {
                        0u32
                    };
                    out.push(feat::Tok { start: s as u32, end: i as u32, ty: TOK_VAR, mods: mods });
                }
            }
            continue;
        }
        i += 1;
    }
}

/// Produce sorted semantic tokens for standalone LIR text `src`.
pub(package) fn semantic_tokens(src: str) Vector<feat::Tok> {
    let mut out = Vector::<feat::Tok>::new();
    let mut i: usize = 0;
    while i < src.len() {
        let le = line_end_from(src, i);
        scan_lir_line(src, i, le, &mut out);
        i = if le < src.len() {
            le + 1
        } else {
            src.len()
        };
    }
    return out;
}
