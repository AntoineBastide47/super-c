// C header binding generator (`super-c bindgen`) and `extern "C"` header-fact extractor.
// Preprocesses C headers via `bindgen::cpp` under `bindgen::ctarget` (never invokes a C compiler),
// parses all included declarations to resolve typedefs, and emits bindings only for declarations
// originating in the requested header (tracked via `# <line> "<file>"` markers).
import stdio;
import std::parallel::atomics as atm;
import std::parallel::runtime as prt;
import std::parallel::sync as psy;
import std::platform::fs;
import module::loader as loader;
import driver::util as *;
import lexer::lexer as lex;
import bindgen::cpp as cpp;
import bindgen::ctarget as ct;

const TK_EOF: i32 = 0;
const TK_IDENT: i32 = 1;
const TK_NUM: i32 = 2;
const TK_PUNCT: i32 = 3;
const TK_STR: i32 = 4;

// Preprocessed C token scanner tracking `#line` provenance (`file`), `#pragma pack` stack state,
// GNU/MSVC layout attributes (`packed`, `aligned`, vector size), and anonymous record counters.
struct Lexer<'a> {
    pub(package) src: str<'a>,
    pub(package) pos: usize,
    pub(package) kind: i32,
    pub(package) start: usize,
    pub(package) end: usize,
    pub(package) file: String,
    pub(package) vec: i64,
    pub(package) lay_attr: bool,
    pub(package) a_packed: bool,
    pub(package) a_align: u32,
    pub(package) a_unknown: bool,
    pub(package) pack: String,
    pub(package) pack_stack: Vector<String>,
    pub(package) pack_unknown: bool,
    pub(package) rec_depth: u32,
    pub(package) anon_n: u32,
}

const fn is_id_start(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_' || c == b'$';
}

const fn is_id_body(c: u8) bool {
    return is_id_start(c) || c >= b'0' && c <= b'9';
}

const fn is_digit(c: u8) bool {
    return c >= b'0' && c <= b'9';
}

extend<'a> Lexer<'a> {
    fn new(src: str<'a>) Lexer<'a> {
        let mut lx = Lexer::<'a> {
            src: src,
            pos: 0,
            kind: TK_EOF,
            start: 0,
            end: 0,
            file: String::new(),
            vec: 0,
            lay_attr: false,
            a_packed: false,
            a_align: 0,
            a_unknown: false,
            pack: String::new(),
            pack_stack: Vector::<String>::new(),
            pack_unknown: false,
            rec_depth: 0,
            anon_n: 0,
        };
        lx.advance();
        return lx;
    }

    const fn text(self: &Lexer<'a>) str<'a> {
        return self.src.slice(self.start, self.end);
    }

    const fn at_punct(self: &Lexer<'a>, c: u8) bool {
        return self.kind == TK_PUNCT && self.end == self.start + 1 && self.src.byte_at(self.start) == c;
    }

    fn line_marker(self: &mut Lexer<'a>) {
        let n = self.src.len();
        let mut i = self.pos + 1;
        while i < n && (self.src.byte_at(i) == b' ' || self.src.byte_at(i) == b'\t') {
            i = i + 1;
        }
        if i < n && is_digit(self.src.byte_at(i)) {
            while i < n && is_digit(self.src.byte_at(i)) {
                i = i + 1;
            }
            while i < n && (self.src.byte_at(i) == b' ' || self.src.byte_at(i) == b'\t') {
                i = i + 1;
            }
            if i < n && self.src.byte_at(i) == b'"' {
                i = i + 1;
                let fs = i;
                while i < n && self.src.byte_at(i) != b'"' {
                    i = i + 1;
                }
                self.file.clear();
                self.file.push_str(self.src.slice(fs, i));
            }
        }
        let at = self.pos;
        while self.pos < n && self.src.byte_at(self.pos) != b'\n' {
            self.pos = self.pos + 1;
        }
        let line = self.src.slice(at, self.pos);
        if line.find("pragma") >= 0 && line.find("pack") >= 0 {
            self.pragma_pack(line);
        }
    }

    fn pragma_pack(self: &mut Lexer<'a>, line: str) {
        let o = line.find_byte(b'(');
        let e = line.find_byte(b')');
        if o < 0 || e < o {
            self.pack_unknown = true;
            return;
        }
        let args = line.slice(o as usize + 1, e as usize);
        if args.trim().len() == 0 {
            self.pack.clear();
            return;
        }
        let mut a: usize = 0;
        for i in 0..args.len() + 1 {
            if i < args.len() && args.byte_at(i) != b',' {
                continue;
            }
            let w = args.slice(a, i).trim();
            a = i + 1;
            if w == "push" {
                if self.pack_stack.len() >= 64 {
                    self.pack_unknown = true;
                    return;
                }
                self.pack_stack.push(self.pack.clone());
            } else if w == "pop" {
                self.pack = self.pack_stack.pop().unwrap_or(String::new());
            } else if w.len() != 0 && w != "show" {
                self.pack.clear();
                self.pack.push_str(w);
            }
        }
    }

    fn advance(self: &mut Lexer<'a>) {
        let n = self.src.len();
        loop {
            while self.pos < n {
                let c = self.src.byte_at(self.pos);
                if c == b'\n' {
                    self.pos = self.pos + 1;
                    while self.pos < n && self.src.byte_at(self.pos) == b'#' {
                        self.line_marker();
                        if self.pos < n {
                            self.pos = self.pos + 1;
                        }
                    }
                    continue;
                }
                if c == b' ' || c == b'\t' || c == b'\r' {
                    self.pos = self.pos + 1;
                    continue;
                }
                break;
            }
            if self.pos == 0 && n != 0 && self.src.byte_at(0) == b'#' {
                self.line_marker();
                continue;
            }
            break;
        }
        if self.pos >= n {
            self.kind = TK_EOF;
            self.start = n;
            self.end = n;
            return;
        }
        let c = self.src.byte_at(self.pos);
        self.start = self.pos;
        if is_id_start(c) {
            while self.pos < n && is_id_body(self.src.byte_at(self.pos)) {
                self.pos = self.pos + 1;
            }
            self.kind = TK_IDENT;
        } else if is_digit(c) {
            while self.pos < n && (is_id_body(self.src.byte_at(self.pos)) || self.src.byte_at(self.pos) == b'.') {
                self.pos = self.pos + 1;
            }
            self.kind = TK_NUM;
        } else if c == b'"' || c == b'\'' {
            let q = c;
            self.pos = self.pos + 1;
            while self.pos < n && self.src.byte_at(self.pos) != q {
                if self.src.byte_at(self.pos) == b'\\' && self.pos + 1 < n {
                    self.pos = self.pos + 1;
                }
                self.pos = self.pos + 1;
            }
            if self.pos < n {
                self.pos = self.pos + 1;
            }
            self.kind = TK_STR;
        } else {
            if c == b'.' && self.pos + 2 < n && self.src.byte_at(self.pos + 1) == b'.' && self.src.byte_at(self.pos + 2) == b'.' {
                self.pos = self.pos + 3;
            } else {
                self.pos = self.pos + 1;
            }
            self.kind = TK_PUNCT;
        }
        self.end = self.pos;
    }

    fn skip_group(self: &mut Lexer<'a>, open: u8, close: u8) {
        if !self.at_punct(open) {
            return;
        }
        let mut depth: i32 = 0;
        loop {
            if self.kind == TK_EOF {
                return;
            }
            if self.at_punct(open) {
                depth = depth + 1;
            } else if self.at_punct(close) {
                depth = depth - 1;
                if depth == 0 {
                    self.advance();
                    return;
                }
            }
            self.advance();
        }
    }
}

const MAX_PTR: usize = 8;

// Parsed C type-specifier and pointer-indirection state lowered to a Super-C FFI type spelling.
struct CType {
    pub(package) base: String,
    pub(package) ptr: usize,
    pub(package) qual: u32, // per-pointer-level `const` bitmask
    pub(package) fnsig: String,
    pub(package) ok: bool,
}

fn ctype_new() CType {
    return CType { base: String::new(), ptr: 0, qual: 0, fnsig: String::new(), ok: true };
}

extend CType {
    fn clone(self: &CType) CType {
        return CType {
            base: String::from_str(&self.base),
            ptr: self.ptr,
            qual: self.qual,
            fnsig: String::from_str(&self.fnsig),
            ok: self.ok,
        };
    }

    const fn qual_at(self: &CType, level: usize) bool {
        return (self.qual >> level as u32 & 1u32) != 0;
    }

    fn render(self: &CType, out: &mut String) {
        if self.fnsig.len() != 0 {
            out.push_str(&self.fnsig);
            return;
        }
        let mut i = self.ptr;
        while i > 0 {
            if self.qual_at(i - 1) {
                out.push_str("*const ");
            } else {
                out.push_str("*mut ");
            }
            i = i - 1;
        }
        out.push_str(&self.base);
    }
}

fn wellknown(name: str, out: &mut String) bool {
    let sub = switch name {
        "size_t" | "uintptr_t" => "usize",
        "ssize_t" | "ptrdiff_t" | "intptr_t" => "isize",
        "int8_t" => "i8",
        "int16_t" => "i16",
        "int32_t" => "i32",
        "int64_t" => "i64",
        "uint8_t" => "u8",
        "uint16_t" => "u16",
        "uint32_t" => "u32",
        "uint64_t" => "u64",
        "_Bool" | "bool" => "bool",
        "va_list" | "__builtin_va_list" | "__gnuc_va_list" => "va_list",
        _ => "",
    };
    if sub.len() == 0 {
        return false;
    }
    out.push_str(sub);
    return true;
}

// Target C ABI integer and pointer byte widths (`short`, `int`, `long`, `long long`, pointer).
struct Widths {
    pub(package) short_b: i32,
    pub(package) int_b: i32,
    pub(package) long_b: i32,
    pub(package) llong_b: i32,
    pub(package) ptr_b: i32,
}

fn int_name(bytes: i32, signed: bool, out: &mut String) {
    let n = pick(signed, "i", "u");
    out.push_str(n);
    if bytes == 1 {
        out.push_str("8");
    } else if bytes == 2 {
        out.push_str("16");
    } else if bytes == 8 {
        out.push_str("64");
    } else {
        out.push_str("32");
    }
}

// Lowered C function parameter `(name, Super-C type)`.
struct Param {
    pub(package) name: String,
    pub(package) ty: String,
}

// Lowered C `extern` function prototype collected for emission into the generated `.spc` binding.
struct FnDecl {
    pub(package) name: String,
    pub(package) params: Vector<Param>,
    pub(package) ret: String,
    pub(package) variadic: bool,
}

// Lowered C `typedef` mapping `name` to target Super-C type `sub` (or marking an opaque handle).
struct Alias {
    pub(package) name: String,
    pub(package) sub: String,
    pub(package) opaque: bool,
    pub(package) ok: bool,
}

// Lowered C struct/union field with optional bitfield width `bits` (`< 0` when not a bitfield).
struct Field {
    pub(package) name: String,
    pub(package) ty: String,
    pub(package) bits: i32,
}

// Lowered C `struct` or `union` declaration retaining packing, alignment, bitfield, and ownership flags.
struct Record {
    pub(package) tag: String,
    pub(package) fields: Vector<Field>,
    pub(package) is_union: bool,
    pub(package) ok: bool,
    pub(package) mine: bool, // true when declared in the target header rather than a transitive include
    pub(package) tagless: bool,
    pub(package) attr: bool,
    pub(package) pack: u32,
    pub(package) anon: bool,
    pub(package) bitf: bool,
    pub(package) packed: bool,
    pub(package) aligned: u32,
}

// Single C enumerator name paired with its evaluated 64-bit integer value.
struct EnumVal {
    pub(package) name: String,
    pub(package) value: i64,
}

// Lowered C `enum` declaration retaining enumerator values and target-header ownership (`mine`).
struct EnumDef {
    pub(package) tag: String,
    pub(package) vals: Vector<EnumVal>,
    pub(package) ok: bool,
    pub(package) mine: bool,
    pub(package) tagless: bool,
}

// Lowered C macro constant or `extern` global variable declaration.
struct ConstDef {
    pub(package) name: String,
    pub(package) ty: String,
    pub(package) value: String,
    pub(package) mutable: bool,
}

// Per-header bindgen accumulator collecting parsed types, functions, constants, macros, and skip counts
// before topological ordering and `.spc` emission.
struct Collected {
    pub(package) aliases: Vector<Alias>,
    pub(package) fns: Vector<FnDecl>,
    pub(package) opaques: Vector<String>,
    pub(package) records: Vector<Record>,
    pub(package) enums: Vector<EnumDef>,
    pub(package) consts: Vector<ConstDef>,
    pub(package) globals: Vector<ConstDef>,
    pub(package) widths: Widths,
    pub(package) cur_mine: bool,
    pub(package) pending_agg: i32,
    pub(package) pending_is_enum: bool,
    pub(package) saw_extern: bool,
    pub(package) skipped: usize,
    pub(package) macros: Map<String, u64>,
    pub(package) statics: Set<String>,
    pub(package) ms_bitfields: bool,
    pub(package) all_protos: bool,
    pub(package) protos: Vector<FnDecl>,
    pub(package) proto_ix: Map<String, u32>,
    pub(package) objs: Map<String, String>,
    pub(package) alias_ix: Map<String, u32>,
    pub(package) opaque_set: Set<String>,
}

const fn noise_word(s: str) bool {
    return s == "__extension__" || s == "__inline" || s == "__inline__" || s == "inline" || s == "__restrict" || s == "__restrict__" || s == "restrict" || s == "_Nullable" || s == "_Nonnull" || s == "_Null_unspecified" || s == "__nullable" || s == "__nonnull" || s == "_Noreturn" || s == "__cdecl" || s == "__stdcall" || s == "__fastcall" || s == "__volatile" || s == "volatile" || s == "_Atomic" || s == "__pragma" || s == "__forceinline";
}

const fn noise_call(s: str) bool {
    return s == "__attribute__" || s == "__attribute" || s == "__declspec" || s == "asm" || s == "__asm" || s == "__asm__" || s == "__has_attribute";
}

const fn keyword(s: str) bool {
    return lex::is_keyword(s) || s == "str" || s == "int";
}

fn safe_name(s: str, out: &mut String) {
    out.push_str(s);
    if keyword(s) {
        out.push_byte(b'_');
    }
}

fn int_const(cd: &ConstDef) bool {
    return switch cd.ty.as_str() {
        "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize" => true,
        _ => false,
    };
}

const fn by_value_base(ty: str) str {
    let mut t = ty;
    while t.len() != 0 && t.byte_at(0) == b'[' {
        t = t.slice(1, t.len());
    }
    let semi = t.find(";");
    if semi >= 0 {
        t = t.slice(0, semi as usize);
    }
    if t.len() == 0 || t.byte_at(0) == b'*' || t.starts_with("fn(") {
        return "";
    }
    return t;
}

fn pin_keyword(s: str, out: &mut String) {
    if keyword(s) {
        out.format_into("    @import(\"{}\")\n", s);
    }
}

const I64_MAX: i64 = 0x7FFFFFFFFFFFFFFF;
const I64_MIN: i64 = -I64_MAX - 1;

const fn int_literal(t: str) i64 {
    let n = t.len();
    if n == 0 {
        return -1;
    }
    let mut i: usize = 0;
    let mut base: i64 = 10;
    if n > 2 && t.byte_at(0) == b'0' && (t.byte_at(1) == b'x' || t.byte_at(1) == b'X') {
        base = 16;
        i = 2;
    } else if n > 2 && t.byte_at(0) == b'0' && (t.byte_at(1) == b'b' || t.byte_at(1) == b'B') {
        base = 2;
        i = 2;
    } else if n > 1 && t.byte_at(0) == b'0' {
        base = 8;
    }
    let mut v: i64 = 0;
    let mut any = false;
    while i < n {
        let ch = t.byte_at(i);
        let mut d: i64 = -1;
        if is_digit(ch) {
            d = ch - b'0';
        } else if base == 16 && ch >= b'a' && ch <= b'f' {
            d = (ch - b'a') as i64 + 10;
        } else if base == 16 && ch >= b'A' && ch <= b'F' {
            d = (ch - b'A') as i64 + 10;
        } else if ch == b'u' || ch == b'U' || ch == b'l' || ch == b'L' {
            break;
        } else {
            return -1;
        }
        if d >= base {
            return -1;
        }
        if v > (I64_MAX - d) / base {
            return -1;
        }
        v = v * base + d;
        any = true;
        i = i + 1;
    }
    if !any {
        return -1;
    }
    return v;
}

extend EnumDef {
    const fn val_of(self: &Self, name: str) Option<i64> {
        for i in 0..self.vals.len() {
            if self.vals[i].name.as_str() == name {
                return Some(self.vals[i].value);
            }
        }
        return None;
    }
}

fn same_origin(a: str, want: str, extra: &Vector<String>) bool {
    if a.len() == 0 {
        return false;
    }
    if a == want {
        return true;
    }
    for i in 0..extra.len() {
        if extra[i].len() != 0 && a.contains(&extra[i]) {
            return true;
        }
    }
    return same_file(a, want);
}

fn preprocess(
    env: &ct::CTarget,
    header: str,
    incs: &Vector<String>,
    mut files: Vector<cpp::VFile>,
    text: &mut String,
    dump: &mut String,
    read: &mut Vector<String>,
    quiet: bool,
) bool {
    for i in 0..env.headers.len() {
        files.push(
            cpp::VFile {
                path: format("{}/{}", ct::BUILTIN_DIR, env.headers[i]),
                text: String::from_str(ct::builtin_header(env.headers[i])),
            },
        );
    }
    let mut has = Vector::<String>::new();
    for i in 0..env.has.len() {
        has.push(String::from_str(env.has[i]));
    }
    let mut pp = cpp::Pp::new(
        cpp::PpConfig {
            quote_dirs: Vector::<String>::new(),
            dirs: incs.clone(),
            sys_dirs: env.sys_dirs.clone(),
            frameworks: env.frameworks.clone(),
            files: files,
            predefs: env.predefs.clone(),
            cmdline: String::new(),
            has: has,
        },
    );
    pp.quiet = quiet;
    let ok = pp.preprocess(header, text);
    *read = replace(&mut pp.disk_paths, Vector::<String>::new());
    if !ok {
        return false;
    }
    pp.dump_macros(dump);
    return true;
}

pub(package) fn header_env(target: i32, arch: i32, sysroot: str, flags: str, env: &mut ct::CTarget) bool {
    return ct::c_target(target, arch, sysroot, env) && ct::apply_c_flags(flags, env);
}

pub(package) fn builtin_env(target: i32, arch: i32, flags: str, env: &mut ct::CTarget) bool {
    return ct::builtin_target(target, arch, env) && ct::apply_c_flags(flags, env);
}

/// Preprocess `pre` under `env` and extract integer values, function signatures, type layouts,
/// aggregate member facts, and ABI shapes for `extern "C"` header verification.
pub(package) fn header_facts(
    env: &ct::CTarget,
    pre: str,
    names: []str,
    vals: &mut Vector<i64>,
    oks: &mut Vector<bool>,
    objs: &mut Vector<String>,
    fns: []str,
    statics: &mut Vector<bool>,
    sigs: &mut Vector<String>,
    types: []str,
    classes: &mut Vector<u8>,
    layouts: &mut Vector<String>,
    sizes: &mut Vector<u64>,
    aggs: []str,
    afacts: &mut Vector<String>,
    shape_of: []str,
    shapes: &mut Vector<String>,
    read: &mut Vector<String>,
) bool {
    let path = "/__sc_header_ints.c";
    let mut probe = format("{}{}\n", pre, HF_BEGIN);
    for k in 0..names.len() {
        probe.format_into("{} {}\n", HF_SEP, names[k]);
    }
    let mut files = Vector::<cpp::VFile>::new();
    files.push(cpp::VFile { path: String::from_str(path), text: probe });
    let mut out = String::new();
    let mut dump = String::new();
    let none = Vector::<String>::new();
    if !preprocess(env, path, &none, files, &mut out, &mut dump, read, true) {
        return false;
    }
    let all = out.as_str();
    let mark = all.find(HF_BEGIN);
    if mark < 0 {
        return false;
    }
    let text = String::from_str(all.slice(0, mark as usize));
    let mut tail = all.slice(mark as usize + HF_BEGIN.len(), all.len());
    let mut c = Collected::new();
    c.index_macros(&dump);
    c.widths = read_widths(&c, &dump);
    let win = String::from_str("_WIN32");
    c.ms_bitfields = c.macros.contains_key(&win);
    c.all_protos = true;
    let mut lx = Lexer::new(&text);
    lx.parse_unit(&mut c, path, &none, &dump);
    let mut ex = String::new();
    for k in 0..names.len() {
        let at = tail.find(HF_SEP);
        if at < 0 {
            return false;
        }
        tail = tail.slice(at as usize + HF_SEP.len(), tail.len());
        let end = tail.find(HF_SEP);
        let seg = if end < 0 {
            tail
        } else {
            tail.slice(0, end as usize)
        };
        ex.clear();
        let mut a: usize = 0;
        for b in 0..seg.len() + 1 {
            if b == seg.len() || seg.byte_at(b) == b'\n' {
                let ln = seg.slice(a, b);
                if !ln.trim().starts_with("#") {
                    ex.push_str(ln);
                    ex.push_byte(b' ');
                }
                a = b + 1;
            }
        }
        let v = ce_cv(ex.as_str().trim(), &c, null, &dump, 0);
        oks.push(v.is_some());
        vals.push(
            if v.is_some() {
                cv_pat(v.unwrap()) as i64
            } else {
                0
            },
        );
        let mut obj = String::from_str(ex.as_str().trim());
        if v.is_none() && c.objs.contains_key(&obj) {
            let ot = c.objs.get(&obj).unwrap().clone();
            obj.push_byte(b' ');
            c_shape(&c, &ot, &mut obj);
        } else {
            obj.clear();
        }
        objs.push(obj);
    }
    for k in 0..fns.len() {
        let key = String::from_str(fns[k]);
        statics.push(c.statics.contains(&key));
        let mut sg = String::new();
        if let Some(i) = c.proto_ix.get(&key) {
            let f = &c.protos[(*i) as usize];
            sg.push_str(pick(f.variadic, "v ", "f "));
            c_shape(&c, &f.ret, &mut sg);
            for q in 0..f.params.len() {
                sg.push_byte(b' ');
                c_shape(&c, &f.params[q].ty, &mut sg);
            }
        }
        sigs.push(sg);
    }
    let mut lv = Vector::<(u32, u8)>::new();
    for k in 0..types.len() {
        let mut cl = scalar_class(&c, types[k]);
        let mut lay = String::new();
        lv.truncate(0);
        let mut size: u32 = 0;
        let mut align: u32 = 0;
        if cl == SC_NONE && c_layout(&c, types[k], 0, false, &mut lv, &mut size, &mut align) {
            cl = SC_REC;
            lay.format_into("{} {}", size, align);
            if size <= 64 {
                for q in 0..lv.len() {
                    lay.format_into(" {}{}", lv[q].0, lv[q].1 as char);
                }
            }
        }
        classes.push(cl);
        layouts.push(lay);
        lv.truncate(0);
        sizes.push(
            if c_layout(&c, types[k], 0, true, &mut lv, &mut size, &mut align) {
                size as u64 << 32 | align as u64
            } else {
                0
            },
        );
    }
    for k in 0..aggs.len() {
        let mut f = String::new();
        agg_facts(&c, &dump, aggs[k], &mut f);
        afacts.push(f);
    }
    for k in 0..shape_of.len() {
        let mut f = String::new();
        c_shape(&c, shape_of[k], &mut f);
        shapes.push(f);
    }
    return true;
}

fn agg_facts(c: &Collected, dump: str, query: str, out: &mut String) {
    let bar = query.find_byte(b'|');
    let cty = if bar < 0 {
        query
    } else {
        query.slice(0, bar as usize)
    };
    let tagged = cty.starts_with("struct ") || cty.starts_with("union ") || cty.starts_with("enum ");
    let name = if tagged {
        cty.slice(cty.find_byte(b' ') as usize + 1, cty.len())
    } else {
        cty
    };
    let mut ri: i32 = -1;
    let mut ei: i32 = -1;
    if tagged {
        if cty.starts_with("enum ") {
            ei = enum_index(c, name, false);
        } else {
            ri = record_index(c, name, false);
        }
    } else {
        let mut t = name;
        for step in 0..c.aliases.len() + 1 {
            ri = record_index(c, t, true);
            ei = enum_index(c, t, true);
            if step != 0 && ri < 0 && ei < 0 {
                ri = record_index(c, t, false);
                ei = enum_index(c, t, false);
            }
            if ri >= 0 || ei >= 0 {
                break;
            }
            let ai = c.alias_of(t);
            if ai < 0 {
                break;
            }
            let al = &c.aliases[ai as usize];
            if !al.ok || al.sub.len() == 0 || al.sub.as_str() == t {
                ri = record_index(c, t, false);
                ei = enum_index(c, t, false);
                break;
            }
            t = al.sub.as_str();
        }
    }
    if ei >= 0 {
        let ed = &c.enums[ei as usize];
        if !ed.ok {
            out.push_str("?");
            return;
        }
        out.push_str("E");
        for q in 0..ed.vals.len() {
            out.format_into(" {}={}", ed.vals[q].name.as_str(), ed.vals[q].value);
        }
        return;
    }
    if ri < 0 {
        return;
    }
    let mut size: u32 = 0;
    let mut align: u32 = 0;
    let mut lv = Vector::<(u32, u8)>::new();
    let r = &c.records[ri as usize];
    if !r.ok || r.attr || !c_layout(c, &r.tag, 0, true, &mut lv, &mut size, &mut align) {
        out.push_str("?");
        return;
    }
    out.format_into("R {} {}", size, align);
    let mut rest = if bar < 0 {
        ""
    } else {
        query.slice(bar as usize + 1, query.len())
    };
    let mut sh = String::new();
    for _ in 0..query.len() {
        if rest.len() == 0 {
            break;
        }
        let e = rest.find_byte(b'|');
        let m = if e < 0 {
            rest
        } else {
            rest.slice(0, e as usize)
        };
        rest = if e < 0 {
            ""
        } else {
            rest.slice(e as usize + 1, rest.len())
        };
        sh.clear();
        let mut off: u32 = 0;
        if member_at(c, dump, ri, m, &mut off, &mut sh) {
            out.format_into(" {}={}={}", m, off, sh.as_str());
        }
    }
}

fn member_at(c: &Collected, dump: str, ri: i32, name: str, off: &mut u32, shape: &mut String) bool {
    let mut path = String::new();
    let mut rec = ri;
    let mut at: u32 = 0;
    let mut ty = String::new();
    let mut o: u32 = 0;
    if !find_member(c, ri, name, 0, &mut o, &mut ty) && !c.macro_value(dump, name, &mut path) {
        return false;
    }
    if path.len() == 0 {
        path.push_str(name);
    }
    let p = path.as_str().trim();
    let mut a: usize = 0;
    for i in 0..p.len() + 1 {
        if i < p.len() && p.byte_at(i) != b'.' {
            continue;
        }
        let seg = p.slice(a, i).trim();
        a = i + 1;
        ty.clear();
        if rec < 0 || !find_member(c, rec, seg, 0, &mut o, &mut ty) {
            return false;
        }
        at += o;
        if i == p.len() {
            *off = at;
            c_shape(c, &ty, shape);
            return true;
        }
        rec = record_of_type(c, &ty);
    }
    return false;
}

fn find_member(c: &Collected, ri: i32, name: str, depth: u32, off: &mut u32, ty: &mut String) bool {
    let r = &c.records[ri as usize];
    let mut offs = Vector::<u32>::new();
    if depth > 8 || !field_offsets(c, ri, &mut offs) {
        return false;
    }
    for k in 0..r.fields.len() {
        if r.fields[k].name.as_str() == name {
            *off = offs[k];
            ty.push_string(&r.fields[k].ty);
            return true;
        }
    }
    for k in 0..r.fields.len() {
        if r.fields[k].name.len() != 0 || r.fields[k].bits >= 0 {
            continue;
        }
        let sub = c.record_of(&r.fields[k].ty);
        let mut o: u32 = 0;
        if sub >= 0 && find_member(c, sub, name, depth + 1, &mut o, ty) {
            *off = offs[k] + o;
            return true;
        }
    }
    return false;
}

fn field_offsets(c: &Collected, ri: i32, out: &mut Vector<u32>) bool {
    let mut lv = Vector::<(u32, u8)>::new();
    let mut size: u32 = 0;
    let mut align: u32 = 0;
    return rec_layout(c, &c.records[ri as usize], 0, true, &mut lv, out, &mut size, &mut align);
}

fn push_leaf(out: &mut Vector<(u32, u8)>, off: u32, code: u8) {
    if off >= 64 {
        return;
    }
    for k in 0..out.len() {
        if out[k].0 == off && out[k].1 == code {
            return;
        }
    }
    out.push((off, code));
}

fn rec_layout(
    c: &Collected,
    r: &Record,
    depth: u32,
    vec: bool,
    out: &mut Vector<(u32, u8)>,
    offs: &mut Vector<u32>,
    size: &mut u32,
    align: &mut u32,
) bool {
    if !r.ok || r.attr {
        return false;
    }
    let mut at: u32 = 0;
    let mut bits: u32 = 0;
    let mut unit: u32 = 0;
    let mut used: u32 = 0;
    let mut al: u32 = 1;
    let mut fl = Vector::<(u32, u8)>::new();
    for k in 0..r.fields.len() {
        fl.truncate(0);
        let mut fs: u32 = 0;
        let mut fa: u32 = 0;
        if !c_layout(c, &r.fields[k].ty, depth + 1, vec, &mut fl, &mut fs, &mut fa) {
            return false;
        }
        if r.packed {
            fa = 1;
        } else if r.pack != 0 && fa > r.pack {
            fa = r.pack;
        }
        let w = r.fields[k].bits;
        if w >= 0 {
            let wb = w as u32;
            if fs == 0 || fs > 8 || wb > fs * 8 {
                return false;
            }
            let code = switch fs {
                1 => b'b',
                2 => b'h',
                4 => b'w',
                _ => b'q',
            };
            if r.is_union {
                if wb != 0 {
                    push_leaf(out, 0, code);
                }
                offs.push(0);
                at = ast_max(at, fs);
                al = ast_max(al, pick(c.ms_bitfields || r.fields[k].name.len() != 0, fa, 1u32));
                continue;
            }
            if c.ms_bitfields {
                if wb == 0 {
                    unit = 0;
                    offs.push(at);
                    continue;
                }
                if unit != fs || used + wb > fs * 8 {
                    let o = at + fa - 1 & ~(fa - 1);
                    push_leaf(out, o, code);
                    at = o + fs;
                    unit = fs;
                    used = 0;
                }
                offs.push(at - fs + used / 8);
                used += wb;
                al = ast_max(al, fa);
                continue;
            }
            let mut b = ast_max(bits, at * 8);
            let ub = fa * 8;
            if wb == 0 {
                b = b + ub - 1 & ~(ub - 1);
            } else if !r.packed && b / ub != (b + wb - 1) / ub {
                b = b + ub - 1 & ~(ub - 1);
            }
            offs.push(b / 8);
            if wb != 0 {
                push_leaf(out, b / 8 & ~(fs - 1), code);
            }
            bits = b + wb;
            at = (bits + 7) / 8;
            if wb != 0 && r.fields[k].name.len() != 0 {
                al = ast_max(al, fa);
            }
            continue;
        }
        unit = 0;
        let o = if r.is_union {
            0u32
        } else {
            at + fa - 1 & ~(fa - 1)
        };
        for q in 0..fl.len() {
            push_leaf(out, o + fl[q].0, fl[q].1);
        }
        offs.push(o);
        at = if r.is_union {
            ast_max(at, fs)
        } else {
            o + fs
        };
        bits = at * 8;
        al = ast_max(al, fa);
    }
    al = ast_max(al, r.aligned);
    *size = at + al - 1 & ~(al - 1);
    *align = al;
    return true;
}

fn pack_moves(c: &Collected, r: &Record) bool {
    let mut lv = Vector::<(u32, u8)>::new();
    for k in 0..r.fields.len() {
        lv.truncate(0);
        let mut fs: u32 = 0;
        let mut fa: u32 = 0;
        if !c_layout(c, &r.fields[k].ty, 0, true, &mut lv, &mut fs, &mut fa) || fa > r.pack {
            return true;
        }
    }
    return false;
}

fn record_of_type(c: &Collected, ty: str) i32 {
    let mut t = ty;
    for _ in 0..c.aliases.len() + 1 {
        let ri = c.record_of(t);
        if ri >= 0 {
            return ri;
        }
        let ai = c.alias_of(t);
        if ai < 0 || !c.aliases[ai as usize].ok || c.aliases[ai as usize].sub.as_str() == t {
            return -1;
        }
        t = c.aliases[ai as usize].sub.as_str();
    }
    return -1;
}

const fn record_index(c: &Collected, tag: str, tagless: bool) i32 {
    for i in 0..c.records.len() {
        if c.records[i].tag.as_str() == tag && c.records[i].tagless == tagless {
            return i as i32;
        }
    }
    return -1;
}

const fn enum_index(c: &Collected, tag: str, tagless: bool) i32 {
    for i in 0..c.enums.len() {
        if c.enums[i].tag.as_str() == tag && c.enums[i].tagless == tagless {
            return i as i32;
        }
    }
    return -1;
}

fn c_shape(c: &Collected, ty: str, out: &mut String) {
    let pb = c.widths.ptr_b as u32;
    let mut t = ty;
    for _ in 0..c.aliases.len() + 64 {
        if t.starts_with("*") || t.starts_with("fn(") {
            out.push_str("p");
            return;
        }
        if t.starts_with("[") && t.ends_with("]") {
            let mut semi: isize = -1;
            for i in 1..t.len() {
                if t.byte_at(i) == b';' {
                    semi = i as isize;
                }
            }
            if semi < 0 || semi as usize + 2 >= t.len() {
                out.push_str("?");
                return;
            }
            out.format_into("[{}]", int_literal(t.slice(semi as usize + 2, t.len() - 1)));
            t = t.slice(1, semi as usize);
            continue;
        }
        let leaf = switch t {
            "i8" => "s1",
            "i16" => "s2",
            "i32" => "s4",
            "i64" => "s8",
            "u8" => "u1",
            "u16" => "u2",
            "u32" => "u4",
            "u64" => "u8",
            "isize" => pick(pb == 8, "s8", "s4"),
            "usize" => pick(pb == 8, "u8", "u4"),
            "char" => "c",
            "bool" => "b",
            "f32" => "f4",
            "f64" => "f8",
            "void" => "-",
            _ => "",
        };
        if leaf.len() != 0 {
            out.push_str(leaf);
            return;
        }
        if t.starts_with("struct ") || t.starts_with("union ") {
            let tag = t.slice(t.find_byte(b' ') as usize + 1, t.len());
            if record_index(c, tag, false) >= 0 {
                out.format_into("r:{}", tag);
            } else {
                out.push_str("?");
            }
            return;
        }
        if t.starts_with("enum ") {
            out.push_str(pick(enum_index(c, t.slice(5, t.len()), false) >= 0, "s4", "?"));
            return;
        }
        let ai = c.alias_of(t);
        if ai >= 0 && c.aliases[ai as usize].ok && c.aliases[ai as usize].sub.len() != 0 && c.aliases[ai as usize].sub.as_str() != t {
            t = c.aliases[ai as usize].sub.as_str();
            continue;
        }
        if ai >= 0 && !c.aliases[ai as usize].ok {
            out.push_str("?");
            return;
        }
        if c.record_of(t) >= 0 {
            out.format_into("r:{}", t);
            return;
        }
        let mut en = false;
        for e in 0..c.enums.len() {
            en = en || c.enums[e].tag.as_str() == t;
        }
        if en {
            out.push_str("s4");
            return;
        }
        let vb = vec_bytes(c, t);
        if vb != 0 {
            out.format_into("v{}", vb);
        } else {
            out.push_str("?");
        }
        return;
    }
    out.push_str("?");
}

fn c_layout(c: &Collected, ty: str, depth: u32, vec: bool, out: &mut Vector<(u32, u8)>, size: &mut u32, align: &mut u32) bool {
    if depth > 8 {
        return false;
    }
    let pb = c.widths.ptr_b as u32;
    if ty.starts_with("*") || ty.starts_with("fn(") {
        *size = pb;
        *align = pb;
        out.push((0, b'p'));
        return true;
    }
    if ty.starts_with("[") && ty.ends_with("]") {
        let mut semi: isize = -1;
        for i in 1..ty.len() {
            if ty.byte_at(i) == b';' {
                semi = i as isize;
            }
        }
        if semi < 0 || semi as usize + 2 >= ty.len() {
            return false;
        }
        let n = int_literal(ty.slice(semi as usize + 2, ty.len() - 1));
        let mut el = Vector::<(u32, u8)>::new();
        let mut es: u32 = 0;
        if n < 0 || !c_layout(c, ty.slice(1, semi as usize), depth + 1, vec, &mut el, &mut es, align) {
            return false;
        }
        *size = es * n as u32;
        let mut k: u32 = 0;
        while k < n as u32 && es > 0 && k * es < 64 {
            for q in 0..el.len() {
                push_leaf(out, k * es + el[q].0, el[q].1);
            }
            k += 1;
        }
        return true;
    }
    let (sz, code) = switch ty {
        "i8" | "u8" | "bool" | "char" => (1u32, b'b'),
        "i16" | "u16" => (2u32, b'h'),
        "i32" | "u32" => (4u32, b'w'),
        "i64" | "u64" => (8u32, b'q'),
        "isize" | "usize" => (
            pb,
            if pb == 8 {
                b'q'
            } else {
                b'w'
            }
        ),
        "f32" => (4u32, b'f'),
        "f64" => (8u32, b'd'),
        _ => (0u32, 0u8),
    };
    if sz != 0 {
        *size = sz;
        *align = sz;
        out.push((0, code));
        return true;
    }
    let vb = vec_bytes(c, ty);
    if vec && vb != 0 {
        *size = vb;
        *align = vb;
        out.push((0, b'v'));
        return true;
    }
    let ri = c.record_of(ty);
    if ri >= 0 {
        let mut offs = Vector::<u32>::new();
        return rec_layout(c, &c.records[ri as usize], depth, vec, out, &mut offs, size, align);
    }
    for e in 0..c.enums.len() {
        let ed = &c.enums[e];
        if ed.tag.as_str() == ty {
            let mut fits = ed.ok;
            for q in 0..ed.vals.len() {
                fits = fits && ed.vals[q].value >= -2147483648 && ed.vals[q].value <= 2147483647;
            }
            if !fits {
                return false;
            }
            *size = 4;
            *align = 4;
            out.push((0, b'w'));
            return true;
        }
    }
    let ai = c.alias_of(ty);
    if ai < 0 {
        return false;
    }
    let al = &c.aliases[ai as usize];
    if !al.ok || al.sub.len() == 0 || al.sub.as_str() == ty {
        return false;
    }
    return c_layout(c, &al.sub, depth + 1, vec, out, size, align);
}

const fn ast_max(a: u32, b: u32) u32 {
    return pick(a > b, a, b);
}

const HF_BEGIN: str = "__sc_hf_begin";
const HF_SEP: str = "__sc_hf_sep";

// Single-byte C ABI shape class tags encoded into `header_facts` signature/shape strings.
pub(package) const SC_NONE: u8 = b'0';
pub(package) const SC_INT: u8 = b'i';
pub(package) const SC_F32: u8 = b'f';
pub(package) const SC_F64: u8 = b'd';
pub(package) const SC_V8: u8 = b'B';
pub(package) const SC_V16: u8 = b'H';
pub(package) const SC_V32: u8 = b'W';
pub(package) const SC_V64: u8 = b'Q';
pub(package) const SC_VF32: u8 = b'F';
pub(package) const SC_VF64: u8 = b'D';
pub(package) const SC_VTUPLE: u8 = b'T';
pub(package) const SC_REC: u8 = b'R';

fn vec_bytes(c: &Collected, name: str) u32 {
    let mut n = name;
    for _ in 0..c.aliases.len() + 1 {
        let x = n.find("x");
        if x > 0 && x as usize + 1 < n.len() && is_digit(n.byte_at(x as usize + 1)) {
            let lanes = int_literal(n.slice(x as usize + 1, n.len()));
            let eb: i64 = switch n.slice(0, x as usize) {
                "i8" | "u8" => 1,
                "i16" | "u16" => 2,
                "i32" | "u32" | "f32" => 4,
                "i64" | "u64" | "f64" => 8,
                _ => 0,
            };
            return if lanes > 0 {
                (lanes * eb) as u32
            } else {
                0
            };
        }
        let ai = c.alias_of(n);
        if ai < 0 || c.aliases[ai as usize].opaque {
            return 0;
        }
        n = c.aliases[ai as usize].sub.as_str();
    }
    return 0;
}

fn vec_tuple(c: &Collected, tag: str) bool {
    let ri = c.record_of(tag);
    if ri < 0 {
        return false;
    }
    let r = &c.records[ri as usize];
    if r.is_union || r.fields.len() == 0 {
        return false;
    }
    for k in 0..r.fields.len() {
        let mut t = r.fields[k].ty.as_str();
        if t.starts_with("[") {
            let semi = t.find(";");
            if semi < 0 {
                return false;
            }
            t = t.slice(1, semi as usize);
        }
        if vec_bytes(c, t) != 16 {
            return false;
        }
    }
    return true;
}

fn scalar_class(c: &Collected, name: str) u8 {
    let mut n = name;
    for _ in 0..c.aliases.len() + 1 {
        let ai = c.alias_of(n);
        if ai < 0 {
            return SC_NONE;
        }
        let al = &c.aliases[ai as usize];
        let sub = al.sub.as_str();
        if al.opaque && al.ok && vec_tuple(c, sub) {
            return SC_VTUPLE;
        }
        if !al.ok || al.opaque {
            return SC_NONE;
        }
        if sub.starts_with("*") || sub.starts_with("fn(") {
            return SC_INT;
        }
        let x = sub.find("x");
        if x > 0 && x as usize + 1 < sub.len() && is_digit(sub.byte_at(x as usize + 1)) {
            let v = switch sub.slice(0, x as usize) {
                "i8" | "u8" => SC_V8,
                "i16" | "u16" => SC_V16,
                "i32" | "u32" => SC_V32,
                "i64" | "u64" => SC_V64,
                "f32" => SC_VF32,
                "f64" => SC_VF64,
                _ => 0u8,
            };
            if v != 0 {
                return v;
            }
        }
        let k = switch sub {
            "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize" | "char" | "bool" => SC_INT,
            "f32" => SC_F32,
            "f64" => SC_F64,
            _ => 0u8,
        };
        if k != 0 {
            return k;
        }
        n = sub;
    }
    return SC_NONE;
}

const fn line_at<'a>(text: str<'a>, i: usize, end: &mut usize) str<'a> {
    let n = text.len();
    let mut e = i;
    while e < n && text.byte_at(e) != b'\n' {
        e = e + 1;
    }
    *end = e;
    return text.slice(i, e);
}

fn read_widths(c: &Collected, dump: str) Widths {
    return Widths {
        short_b: size_macro(c, dump, "__SIZEOF_SHORT__", 2),
        int_b: size_macro(c, dump, "__SIZEOF_INT__", 4),
        long_b: size_macro(c, dump, "__SIZEOF_LONG__", 8),
        llong_b: size_macro(c, dump, "__SIZEOF_LONG_LONG__", 8),
        ptr_b: size_macro(c, dump, "__SIZEOF_POINTER__", 8),
    };
}

fn size_macro(c: &Collected, dump: str, name: str, dflt: i32) i32 {
    let mut v = String::new();
    if !c.macro_value(dump, name, &mut v) {
        return dflt;
    }
    let b = macro_int(&v);
    if b <= 0 {
        return dflt;
    }
    return b;
}

const fn macro_int(line: str) i32 {
    let n = line.len();
    let mut i = n;
    while i > 0 && line.byte_at(i - 1) != b' ' {
        i = i - 1;
    }
    if n - i > 4 || n == i {
        return 0;
    }
    let mut v: i32 = 0;
    while i < n {
        let ch = line.byte_at(i);
        if !is_digit(ch) {
            return 0;
        }
        v = v * 10 + (ch - b'0') as i32;
        i = i + 1;
    }
    return v;
}

// Recursive-descent constant-expression evaluator for C enum values and object-like `#define` macros.
struct CExpr<'a> {
    pub(package) lx: Lexer<'a>,
    pub(package) ok: bool,
}

// Evaluated C integer constant carrying raw 64-bit bits, bit-width, and signedness for promotion rules.
struct CV {
    pub(package) v: u64,
    pub(package) bits: u32,
    pub(package) uns: bool,
}

const CE_DEPTH: i32 = 8;
const U64_MAX: u64 = 0xFFFFFFFFFFFFFFFF;

const fn mask(bits: u32) u64 {
    return U64_MAX >> 64 - bits;
}

const fn sext(v: u64, bits: u32) i64 {
    return (v << 64 - bits) as i64 >> 64 - bits;
}

const fn cv_int(v: i64) CV {
    return CV { v: v as u64 & mask(32), bits: 32, uns: false };
}

const fn cv_pat(x: CV) u64 {
    if x.uns {
        return x.v;
    }
    return sext(x.v, x.bits) as u64;
}

const fn cv_fits(x: CV, bits: u32, uns: bool) bool {
    if !x.uns && sext(x.v, x.bits) < 0 {
        return !uns && sext(x.v, x.bits) >= sext(~(mask(bits) >> 1), 64);
    }
    return x.v <= mask(bits) >> (!uns) as u32;
}

const fn int_ty(sub: str, ptr_bits: u32, bits: &mut u32, uns: &mut bool) bool {
    let b: u32 = switch sub {
        "i8" | "u8" => 8,
        "i16" | "u16" => 16,
        "i32" | "u32" => 32,
        "i64" | "u64" => 64,
        "isize" | "usize" => ptr_bits,
        _ => 0,
    };
    *bits = b;
    *uns = sub.len() != 0 && sub.byte_at(0) == b'u';
    return b != 0;
}

const fn lit_cv(t: str, w: &Widths) Option<CV> {
    let n = t.len();
    let mut i: usize = 0;
    let mut base: u64 = 10;
    if n > 2 && t.byte_at(0) == b'0' && (t.byte_at(1) == b'x' || t.byte_at(1) == b'X') {
        base = 16;
        i = 2;
    } else if n > 2 && t.byte_at(0) == b'0' && (t.byte_at(1) == b'b' || t.byte_at(1) == b'B') {
        base = 2;
        i = 2;
    } else if t.byte_at(0) == b'0' {
        base = 8;
    }
    let mut v: u64 = 0;
    let mut any = false;
    while i < n {
        let ch = t.byte_at(i);
        let mut d: u64 = 16;
        if is_digit(ch) {
            d = ch - b'0';
        } else if base == 16 && ch >= b'a' && ch <= b'f' {
            d = ch - b'a' + 10;
        } else if base == 16 && ch >= b'A' && ch <= b'F' {
            d = ch - b'A' + 10;
        } else {
            break;
        }
        if d >= base || v > (U64_MAX - d) / base {
            return None;
        }
        v = v * base + d;
        any = true;
        i += 1;
    }
    let mut us: u32 = 0;
    let mut ls: u32 = 0;
    while i < n {
        let ch = t.byte_at(i);
        if ch == b'u' || ch == b'U' {
            us += 1;
        } else if ch == b'l' || ch == b'L' {
            ls += 1;
        } else {
            return None;
        }
        i += 1;
    }
    if !any || us > 1 || ls > 2 {
        return None;
    }
    for k in ls..3 {
        let wb = if k == 0 {
            w.int_b
        } else if k == 1 {
            w.long_b
        } else {
            w.llong_b
        } as u32 * 8;
        if us == 0 && v <= mask(wb) >> 1 {
            return Some(CV { v: v, bits: wb, uns: false });
        }
        if (us == 1 || base != 10) && v <= mask(wb) {
            return Some(CV { v: v, bits: wb, uns: true });
        }
    }
    return None;
}

extend CExpr {
    const fn to_ty(self: &mut Self, x: CV, bits: u32, uns: bool) CV {
        if !uns && !cv_fits(x, bits, false) {
            self.ok = false;
        }
        return CV { v: cv_pat(x) & mask(bits), bits: bits, uns: uns };
    }

    const fn cast(self: &mut Self, x: CV, bits: u32, uns: bool) CV {
        let r = self.to_ty(x, bits, uns);
        if bits < 32 {
            return CV { v: cv_pat(r) & mask(32), bits: 32, uns: false };
        }
        return r;
    }

    const fn add_checked(self: &mut Self, a: i64, b: i64) i64 {
        if b > 0 && a > I64_MAX - b || b < 0 && a < I64_MIN - b {
            self.ok = false;
            return 0;
        }
        return a + b;
    }

    const fn sub_checked(self: &mut Self, a: i64, b: i64) i64 {
        if b < 0 && a > I64_MAX + b || b > 0 && a < I64_MIN + b {
            self.ok = false;
            return 0;
        }
        return a - b;
    }

    const fn mul_checked(self: &mut Self, a: i64, b: i64) i64 {
        let mut over = false;
        if a > 0 {
            if b > 0 {
                over = a > I64_MAX / b;
            } else {
                over = b < I64_MIN / a;
            }
        } else if a < 0 {
            if b > 0 {
                over = a < I64_MIN / b;
            } else if b < 0 {
                over = a < I64_MAX / b;
            }
        }
        if over {
            self.ok = false;
            return 0;
        }
        return a * b;
    }

    const fn arith(self: &mut Self, a: CV, b: CV, op: u8) CV {
        let mut bits = pick(a.bits > b.bits, a.bits, b.bits);
        let mut uns = a.uns;
        if a.uns != b.uns {
            let (ub, sb) = if a.uns {
                (a.bits, b.bits)
            } else {
                (b.bits, a.bits)
            };
            uns = ub >= sb;
            if !uns {
                bits = sb;
            }
        }
        let x = self.to_ty(a, bits, uns).v;
        let y = self.to_ty(b, bits, uns).v;
        if (op == b'/' || op == b'%') && y == 0 {
            self.ok = false;
            return cv_int(0);
        }
        if op == b'&' || op == b'^' || op == b'|' {
            let r = switch op {
                b'&' => x & y,
                b'^' => x ^ y,
                _ => x | y,
            };
            return CV { v: r, bits: bits, uns: uns };
        }
        if uns {
            let r = switch op {
                b'+' => x.wrapping_add(y),
                b'-' => x.wrapping_sub(y),
                b'*' => x.wrapping_mul(y),
                b'/' => x / y,
                _ => x % y,
            };
            return CV { v: r & mask(bits), bits: bits, uns: true };
        }
        let sx = sext(x, bits);
        let sy = sext(y, bits);
        if (op == b'/' || op == b'%') && sx == I64_MIN && sy == -1 {
            self.ok = false;
            return cv_int(0);
        }
        let r = switch op {
            b'+' => self.add_checked(sx, sy),
            b'-' => self.sub_checked(sx, sy),
            b'*' => self.mul_checked(sx, sy),
            b'/' => sx / sy,
            _ => sx % sy,
        };
        let out = CV { v: r as u64, bits: 64, uns: false };
        if !cv_fits(out, bits, false) {
            self.ok = false;
        }
        return CV { v: r as u64 & mask(bits), bits: bits, uns: false };
    }

    const fn shift(self: &mut Self, a: CV, s: CV, left: bool) CV {
        if !s.uns && sext(s.v, s.bits) < 0 || cv_pat(s) >= a.bits as u64 {
            self.ok = false;
            return cv_int(0);
        }
        let n = cv_pat(s) as u32;
        if !left {
            if a.uns {
                return CV { v: a.v >> n, bits: a.bits, uns: true };
            }
            return CV { v: (sext(a.v, a.bits) >> n) as u64 & mask(a.bits), bits: a.bits, uns: false };
        }
        if !a.uns && (sext(a.v, a.bits) < 0 || a.v > mask(a.bits) >> n) {
            self.ok = false;
            return cv_int(0);
        }
        return CV { v: a.v << n & mask(a.bits), bits: a.bits, uns: a.uns };
    }

    fn cast_type(self: &mut Self, c: &Collected, dump: str, bits: &mut u32, uns: &mut bool) bool {
        let (p0, s0, e0, k0) = (self.lx.pos, self.lx.start, self.lx.end, self.lx.kind);
        let mut longs: u32 = 0;
        let mut shorts: u32 = 0;
        let mut chars: u32 = 0;
        let mut words: u32 = 0;
        let mut sign: u32 = 0;
        let mut named = String::new();
        let mut ok = true;
        while ok && self.lx.kind == TK_IDENT {
            let t = self.lx.text();
            switch t {
                "long" => longs += 1,
                "short" => shorts += 1,
                "char" => chars += 1,
                "signed" | "__signed__" => sign = 1,
                "unsigned" => sign = 2,
                "int" | "const" | "volatile" => {},
                _ => {
                    ok = named.len() == 0;
                    named.push_str(t);
                },
            }
            words += 1;
            self.lx.advance();
        }
        let mut stars: u32 = 0;
        while ok && self.lx.at_punct(b'*') {
            stars += 1;
            self.lx.advance();
        }
        ok = ok && words != 0 && self.lx.at_punct(b')');
        let mut pr = String::new();
        let pb = if c.macro_value(dump, "__SIZEOF_POINTER__", &mut pr) {
            int_literal(&pr) as u32 * 8
        } else {
            0
        };
        let ai = c.alias_of(&named);
        let ptr_alias = ai >= 0 && c.aliases.at(ai as usize).ok && (c.aliases.at(ai as usize).sub.as_str().starts_with(
            "*",
        ) || c.aliases.at(ai as usize).sub.as_str().starts_with("fn("));
        if ok && (stars != 0 || named.len() != 0 && ptr_alias) {
            ok = pb != 0;
            *bits = pb;
            *uns = true;
        } else if ok && named.len() != 0 {
            let mut sub = String::new();
            if !wellknown(&named, &mut sub) {
                if ai >= 0 && !c.aliases.at(ai as usize).opaque && c.aliases.at(ai as usize).ok {
                    sub.push_string(&c.aliases.at(ai as usize).sub);
                }
            }
            ok = longs + shorts + chars + sign == 0 && int_ty(&sub, pb, bits, uns);
        } else if ok {
            ok = chars == 0 || sign != 0 && chars == 1 && longs + shorts == 0;
            *uns = sign == 2;
            *bits = if chars != 0 {
                8u32
            } else if shorts != 0 {
                c.widths.short_b as u32 * 8
            } else if longs == 1 {
                c.widths.long_b as u32 * 8
            } else if longs > 1 {
                c.widths.llong_b as u32 * 8
            } else {
                c.widths.int_b as u32 * 8
            };
        }
        if ok {
            self.lx.advance();
            return true;
        }
        self.lx.pos = p0;
        self.lx.start = s0;
        self.lx.end = e0;
        self.lx.kind = k0;
        return false;
    }

    fn ex_ident(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32, name: str) CV {
        if e != null {
            let ed: &EnumDef = unsafe &*e;
            let v = ed.val_of(name);
            if v.is_some() {
                return CExpr::enum_cv(v.unwrap());
            }
        }
        for i in 0..c.consts.len() {
            if c.consts[i].name.as_str() == name {
                let lit = int_literal(&c.consts[i].value);
                let mut bits: u32 = 0;
                let mut uns = false;
                if lit >= 0 && int_ty(&c.consts[i].ty, 64, &mut bits, &mut uns) {
                    return self.cast(CV { v: lit as u64, bits: 64, uns: false }, bits, uns);
                }
            }
        }
        for i in 0..c.enums.len() {
            let v = c.enums.at(i).val_of(name);
            if v.is_some() {
                return CExpr::enum_cv(v.unwrap());
            }
        }
        if depth < CE_DEPTH {
            let mut raw = String::new();
            let got = c.macro_value(dump, name, &mut raw);
            if got && raw.len() != 0 {
                let v = ce_cv(&raw, c, e, dump, depth + 1);
                if v.is_some() {
                    return v.unwrap();
                }
            }
        }
        self.ok = false;
        return cv_int(0);
    }

    const fn enum_cv(v: i64) CV {
        let x = CV { v: v as u64, bits: 64, uns: false };
        if cv_fits(x, 32, false) {
            return cv_int(v);
        }
        return x;
    }

    fn ex_primary(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        if self.lx.kind == TK_EOF {
            self.ok = false;
            return cv_int(0);
        }
        if self.lx.at_punct(b'(') {
            self.lx.advance();
            let mut bits: u32 = 0;
            let mut uns = false;
            if self.cast_type(c, dump, &mut bits, &mut uns) {
                let x = self.ex_unary(c, e, dump, depth);
                return self.cast(x, bits, uns);
            }
            let v = self.ex_or(c, e, dump, depth);
            if !self.lx.at_punct(b')') {
                self.ok = false;
                return cv_int(0);
            }
            self.lx.advance();
            return v;
        }
        if self.lx.kind == TK_NUM {
            let v = lit_cv(self.lx.text(), &c.widths);
            self.lx.advance();
            if v.is_none() {
                self.ok = false;
                return cv_int(0);
            }
            return v.unwrap();
        }
        if self.lx.kind == TK_STR && self.lx.text().byte_at(0) == b'\'' {
            let t = self.lx.text();
            self.lx.advance();
            if t.len() == 3 {
                return cv_int(t.byte_at(1));
            }
            self.ok = false;
            return cv_int(0);
        }
        if self.lx.kind == TK_IDENT {
            let nm = String::from_str(self.lx.text());
            self.lx.advance();
            return self.ex_ident(c, e, dump, depth, &nm);
        }
        self.ok = false;
        return cv_int(0);
    }

    fn sizeof_type(self: &mut Self, c: &Collected, dump: str) u64 {
        let mut bits: u32 = 0;
        let mut uns = false;
        if self.cast_type(c, dump, &mut bits, &mut uns) {
            return bits as u64 / 8;
        }
        if self.lx.kind == TK_IDENT && (self.lx.text() == "struct" || self.lx.text() == "union") {
            self.lx.advance();
        }
        if self.lx.kind != TK_IDENT {
            return 0;
        }
        let name = String::from_str(self.lx.text());
        self.lx.advance();
        if !self.lx.at_punct(b')') {
            return 0;
        }
        self.lx.advance();
        let ai = c.alias_of(&name);
        let ty = if ai >= 0 && c.aliases.at(ai as usize).ok && !c.aliases.at(ai as usize).opaque {
            c.aliases.at(ai as usize).sub.as_str()
        } else {
            name.as_str()
        };
        let mut lv = Vector::<(u32, u8)>::new();
        let mut size: u32 = 0;
        let mut align: u32 = 0;
        if !c_layout(c, ty, 0, true, &mut lv, &mut size, &mut align) {
            return 0;
        }
        return size;
    }

    fn ex_unary(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        if self.lx.kind == TK_IDENT && self.lx.text() == "sizeof" {
            self.lx.advance();
            let n = if self.lx.at_punct(b'(') {
                self.lx.advance();
                self.sizeof_type(c, dump)
            } else {
                0
            };
            if n == 0 {
                self.ok = false;
                return cv_int(0);
            }
            return CV { v: n, bits: c.widths.ptr_b as u32 * 8, uns: true };
        }
        if self.lx.at_punct(b'-') {
            self.lx.advance();
            let x = self.ex_unary(c, e, dump, depth);
            return self.arith(CV { v: 0, bits: x.bits, uns: x.uns }, x, b'-');
        }
        if self.lx.at_punct(b'+') {
            self.lx.advance();
            return self.ex_unary(c, e, dump, depth);
        }
        if self.lx.at_punct(b'~') {
            self.lx.advance();
            let x = self.ex_unary(c, e, dump, depth);
            return CV { v: ~x.v & mask(x.bits), bits: x.bits, uns: x.uns };
        }
        if self.lx.at_punct(b'!') {
            self.lx.advance();
            let x = self.ex_unary(c, e, dump, depth);
            if x.v == 0 {
                return cv_int(1);
            }
            return cv_int(0);
        }
        return self.ex_primary(c, e, dump, depth);
    }

    fn ex_mul(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        let mut v = self.ex_unary(c, e, dump, depth);
        while self.lx.at_punct(b'*') || self.lx.at_punct(b'/') || self.lx.at_punct(b'%') {
            let op = self.lx.text().byte_at(0);
            self.lx.advance();
            let r = self.ex_unary(c, e, dump, depth);
            v = self.arith(v, r, op);
        }
        return v;
    }

    fn ex_add(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        let mut v = self.ex_mul(c, e, dump, depth);
        while self.lx.at_punct(b'+') || self.lx.at_punct(b'-') {
            let op = self.lx.text().byte_at(0);
            self.lx.advance();
            let r = self.ex_mul(c, e, dump, depth);
            v = self.arith(v, r, op);
        }
        return v;
    }

    fn ex_shift(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        let mut v = self.ex_add(c, e, dump, depth);
        while self.lx.at_punct(b'<') || self.lx.at_punct(b'>') {
            let left = self.lx.at_punct(b'<');
            self.lx.advance();
            if left && !self.lx.at_punct(b'<') || !left && !self.lx.at_punct(b'>') {
                self.ok = false;
                return v;
            }
            self.lx.advance();
            let sh = self.ex_add(c, e, dump, depth);
            v = self.shift(v, sh, left);
        }
        return v;
    }

    fn ex_and(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        let mut v = self.ex_shift(c, e, dump, depth);
        while self.lx.at_punct(b'&') {
            self.lx.advance();
            if self.lx.at_punct(b'&') {
                self.ok = false;
                return v;
            }
            let r = self.ex_shift(c, e, dump, depth);
            v = self.arith(v, r, b'&');
        }
        return v;
    }

    fn ex_xor(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        let mut v = self.ex_and(c, e, dump, depth);
        while self.lx.at_punct(b'^') {
            self.lx.advance();
            let r = self.ex_and(c, e, dump, depth);
            v = self.arith(v, r, b'^');
        }
        return v;
    }

    fn ex_or(self: &mut Self, c: &Collected, e: *const EnumDef, dump: str, depth: i32) CV {
        let mut v = self.ex_xor(c, e, dump, depth);
        while self.lx.at_punct(b'|') {
            self.lx.advance();
            if self.lx.at_punct(b'|') {
                self.ok = false;
                return v;
            }
            let r = self.ex_xor(c, e, dump, depth);
            v = self.arith(v, r, b'|');
        }
        return v;
    }
}

fn ce_cv(text: str, c: &Collected, e: *const EnumDef, dump: str, depth: i32) Option<CV> {
    if text.len() == 0 || depth > CE_DEPTH {
        return None;
    }
    let mut x = CExpr::<'_> { lx: Lexer::new(text), ok: true };
    let v = x.ex_or(c, e, dump, depth);
    if x.ok && x.lx.kind == TK_EOF {
        return Some(v);
    }
    return None;
}

fn ce_eval(text: str, c: &Collected, e: *const EnumDef, dump: str, depth: i32) Option<i64> {
    let r = ce_cv(text, c, e, dump, depth);
    if r.is_some() && cv_fits(r.unwrap(), 64, false) {
        return Some(cv_pat(r.unwrap()) as i64);
    }
    return None;
}

fn header_macro_names(src: str, out: &mut Vector<String>) {
    let n = src.len();
    let mut i: usize = 0;
    while i < n {
        let mut e = i;
        while e < n && src.byte_at(e) != b'\n' {
            e = e + 1;
        }
        let mut k = i;
        while k < e && (src.byte_at(k) == b' ' || src.byte_at(k) == b'\t') {
            k = k + 1;
        }
        if k < e && src.byte_at(k) == b'#' {
            k = k + 1;
            while k < e && (src.byte_at(k) == b' ' || src.byte_at(k) == b'\t') {
                k = k + 1;
            }
            if k + 6 <= e && src.slice(k, k + 6) == "define" {
                k = k + 6;
                while k < e && (src.byte_at(k) == b' ' || src.byte_at(k) == b'\t') {
                    k = k + 1;
                }
                let ns = k;
                while k < e && is_id_body(src.byte_at(k)) {
                    k = k + 1;
                }
                if k > ns && (k >= e || src.byte_at(k) != b'(') {
                    out.push(String::from_str(src.slice(ns, k)));
                }
            }
        }
        i = e + 1;
    }
}

const fn strip_parens(v: str) str {
    let mut s = v;
    loop {
        if s.len() < 2 || s.byte_at(0) != b'(' || s.byte_at(s.len() - 1) != b')' {
            return s;
        }
        let mut depth: i32 = 0;
        let mut k: usize = 0;
        let mut matched = true;
        while k < s.len() {
            if s.byte_at(k) == b'(' {
                depth = depth + 1;
            } else if s.byte_at(k) == b')' {
                depth = depth - 1;
                if depth == 0 && k + 1 != s.len() {
                    matched = false;
                }
            }
            k = k + 1;
        }
        if !matched {
            return s;
        }
        s = s.slice(1, s.len() - 1);
    }
}

const fn is_float_text(v: str) bool {
    let n = v.len();
    let mut i: usize = 0;
    let mut has_int = false;
    while i < n && is_digit(v.byte_at(i)) {
        has_int = true;
        i = i + 1;
    }
    let mut has_dot = false;
    let mut has_frac = false;
    if i < n && v.byte_at(i) == b'.' {
        has_dot = true;
        i = i + 1;
        while i < n && is_digit(v.byte_at(i)) {
            has_frac = true;
            i = i + 1;
        }
    }
    if !has_int && !has_frac {
        return false;
    }
    let mut has_exp = false;
    if i < n && (v.byte_at(i) == b'e' || v.byte_at(i) == b'E') {
        has_exp = true;
        i = i + 1;
        if i < n && (v.byte_at(i) == b'+' || v.byte_at(i) == b'-') {
            i = i + 1;
        }
        let mut exp_digits = false;
        while i < n && is_digit(v.byte_at(i)) {
            exp_digits = true;
            i = i + 1;
        }
        if !exp_digits {
            return false;
        }
    }
    if !has_dot && !has_exp {
        return false;
    }
    if i < n && (v.byte_at(i) == b'f' || v.byte_at(i) == b'F' || v.byte_at(i) == b'l' || v.byte_at(i) == b'L') {
        i = i + 1;
    }
    return i == n;
}

fn macro_const(name: str, raw: str, c: &Collected, dump: str, out: &mut ConstDef) bool {
    let v = strip_parens(raw);
    if v.len() == 0 {
        return false;
    }
    if v.len() >= 2 && v.byte_at(0) == b'"' && v.byte_at(v.len() - 1) == b'"' {
        let mut single_str = true;
        let mut si: usize = 1;
        while si < v.len() - 1 {
            let sc = v.byte_at(si);
            if sc == b'\\' {
                if si + 1 >= v.len() - 1 {
                    single_str = false;
                    break;
                }
                si = si + 2;
                continue;
            }
            if sc == b'"' {
                single_str = false;
                break;
            }
            si = si + 1;
        }
        if single_str {
            out.name.push_str(name);
            out.ty.push_str("str<'static>");
            out.value.push_str(v);
            return true;
        }
    }
    let mut body = v;
    let mut neg = false;
    if body.byte_at(0) == b'-' {
        neg = true;
        body = body.slice(1, body.len());
    }
    if body.len() == 0 {
        return false;
    }
    if is_float_text(body) {
        let mut k = body.len();
        while k > 0 && (body.byte_at(k - 1) == b'f' || body.byte_at(k - 1) == b'F' || body.byte_at(k - 1) == b'l' || body.byte_at(
            k - 1,
        ) == b'L') {
            k = k - 1;
        }
        out.name.push_str(name);
        out.ty.push_str("f64");
        if neg {
            out.value.push_byte(b'-');
        }
        out.value.push_str(body.slice(0, k));
        return true;
    }
    let r = ce_cv(v, c, null, dump, 0);
    if r.is_none() || !cv_fits(r.unwrap(), 64, false) {
        return false;
    }
    let x = r.unwrap();
    let iv = cv_pat(x) as i64;
    out.name.push_str(name);
    out.ty.push_str(
        if x.uns && iv > 0xFFFFFFFF {
            "u64"
        } else if x.uns {
            "u32"
        } else if cv_fits(x, 32, false) {
            "i32"
        } else {
            "i64"
        },
    );
    out.value.format_into("{}", iv);
    return true;
}

const fn type_mentions(ty: str, name: str) bool {
    let n = ty.len();
    let m = name.len();
    if m == 0 || n < m {
        return false;
    }
    let mut i: usize = 0;
    while i + m <= n {
        if ty.slice(i, i + m) == name {
            let before_ok = i == 0 || !is_id_body(ty.byte_at(i - 1));
            let after_ok = i + m == n || !is_id_body(ty.byte_at(i + m));
            if before_ok && after_ok {
                return true;
            }
        }
        i = i + 1;
    }
    return false;
}

fn run_one(
    header: str,
    out_path: str,
    link: str,
    spelling_in: str,
    incs: &Vector<String>,
    froms: &Vector<String>,
    env: &ct::CTarget,
) i32 {
    let mut hdr = String::from_str(header);
    if let Ok(abs) = fs::realpath(header) {
        hdr = abs;
    }
    let mut spelling = String::from_str(spelling_in);
    if spelling.len() == 0 {
        spelling.push_str(header);
    }

    let mut c = Collected::new();

    let mut text = String::new();
    let mut mdump = String::new();
    let mut read = Vector::<String>::new();
    if !preprocess(env, &hdr, incs, Vector::<cpp::VFile>::new(), &mut text, &mut mdump, &mut read, false) {
        eprintln("super-c: the preprocessor failed on '{}'", header);
        return 1;
    }
    c.index_macros(&mdump);
    c.widths = read_widths(&c, &mdump);
    let win = String::from_str("_WIN32");
    c.ms_bitfields = c.macros.contains_key(&win);
    let mut lx = Lexer::new(&text);
    lx.parse_unit(&mut c, &hdr, froms, &mdump);
    c.collect_consts(&hdr, &mdump);
    c.demote_opaque_holders();
    let mut out = String::new();
    c.emit(&spelling, link, &mut out);
    return write_out(&out, out_path, c.fns.len(), c.skipped);
}

fn write_out(text: str, out_path: str, nfns: usize, skipped: usize) i32 {
    if out_path.len() == 0 {
        if unsafe stdio::fwrite(text.ptr(), 1, text.len(), stdio::stdout()) != text.len() {
            unsafe stdio::fputs("super-c: cannot write the bindings to stdout\n".ptr() as *const char, stdio::stderr());
            return 1;
        }
        return 0;
    }
    if !write_file_atomic(out_path, text) {
        unsafe stdio::fprintf(
            stdio::stderr(),
            "super-c: cannot write '%.*s'\n".ptr() as *const char,
            out_path.len() as i32,
            out_path.ptr(),
        );
        return 1;
    }
    unsafe stdio::fprintf(
        stdio::stdout(),
        "bindgen: %d function(s) -> %.*s\n".ptr() as *const char,
        nfns as i32,
        out_path.len() as i32,
        out_path.ptr(),
    );
    if skipped != 0 {
        unsafe stdio::fprintf(
            stdio::stderr(),
            "bindgen: %d function(s) skipped -- a parameter or return type has no Super-C form\n".ptr() as *const char,
            skipped as i32,
        );
    }
    return 0;
}

// Single header-to-`.spc` bindgen work item mapping an input header path to its output `.spc` file.
struct Job {
    pub(package) path: String,
    pub(package) spelling: String,
    pub(package) out: String,
}

fn join_path(a: str, b: str) String {
    let mut p = String::from_str(a);
    if p.len() != 0 && !p.as_str().ends_with("/") {
        p.push_byte(b'/');
    }
    p.push_str(b);
    return p;
}

const fn dir_part(p: str) str {
    let mut k = p.len();
    while k > 0 && p.byte_at(k - 1) != b'/' {
        k = k - 1;
    }
    if k == 0 {
        return "";
    }
    return p.slice(0, k - 1);
}

const fn stem_of(p: str) str {
    let base = loader::basename_of(p);
    if base.ends_with(".h") {
        return base.slice(0, base.len() - 2);
    }
    return base;
}

fn module_stem(p: str, out: &mut String) {
    let st = stem_of(p);
    for i in 0..st.len() {
        let ch = st.byte_at(i);
        if is_id_body(ch) {
            out.push_byte(ch);
        } else {
            out.push_byte(b'_');
        }
    }
}

fn walk_headers(dir: str, rel: str, out_dir: str, jobs: &mut Vector<Job>) bool {
    let listed = list_dir(dir, false);
    if listed.is_none() {
        unsafe stdio::fprintf(
            stdio::stderr(),
            "super-c: cannot read directory '%.*s'\n".ptr() as *const char,
            dir.len() as i32,
            dir.ptr(),
        );
        return false;
    }
    let mut names = listed.unwrap();
    names.sort();
    let mut ok = true;
    for i in 0..names.len() {
        let child = join_path(dir, &names[i]);
        let crel = join_path(rel, &names[i]);
        if is_dir(&child) {
            if !walk_headers(&child, &crel, out_dir, jobs) {
                ok = false;
            }
        } else if names[i].as_str().ends_with(".h") {
            let o = join_path(out_dir, dir_part(&crel));
            let mut leaf = String::new();
            module_stem(&crel, &mut leaf);
            leaf.push_str(".spc");
            let full = join_path(&o, &leaf);
            jobs.push(Job { path: child, spelling: crel, out: full });
            continue;
        }
    }
    return ok;
}

// Per-job bindgen outcome buffered by worker threads for deterministic stdout/stderr replay.
struct BgJobResult {
    rc: i32,
    out_msg: String,
    err_msg: String,
}

fn run_one_buf(
    header: str,
    out_path: str,
    link: str,
    spelling_in: str,
    incs: &Vector<String>,
    froms: &Vector<String>,
    env: &ct::CTarget,
) BgJobResult {
    let mut hdr = String::from_str(header);
    if let Ok(abs) = fs::realpath(header) {
        hdr = abs;
    }
    let mut spelling = String::from_str(spelling_in);
    if spelling.len() == 0 {
        spelling.push_str(header);
    }

    let mut c = Collected::new();
    let mut text = String::new();
    let mut mdump = String::new();
    let mut read = Vector::<String>::new();
    if !preprocess(env, &hdr, incs, Vector::<cpp::VFile>::new(), &mut text, &mut mdump, &mut read, false) {
        return BgJobResult {
            rc: 1,
            out_msg: String::new(),
            err_msg: format("super-c: the preprocessor failed on '{}'\n", header),
        };
    }
    c.index_macros(&mdump);
    c.widths = read_widths(&c, &mdump);
    let win = String::from_str("_WIN32");
    c.ms_bitfields = c.macros.contains_key(&win);
    let mut lx = Lexer::new(&text);
    lx.parse_unit(&mut c, &hdr, froms, &mdump);
    c.collect_consts(&hdr, &mdump);
    c.demote_opaque_holders();
    let mut out = String::new();
    c.emit(&spelling, link, &mut out);
    if !write_file_atomic(out_path, &out) {
        return BgJobResult { rc: 1, out_msg: String::new(), err_msg: format("super-c: cannot write '{}'\n", out_path) };
    }
    let mut err_msg = String::new();
    if c.skipped != 0 {
        err_msg = format(
            "bindgen: {} function(s) skipped -- a parameter or return type has no Super-C form\n",
            c.skipped as i32,
        );
    }
    return BgJobResult {
        rc: 0,
        out_msg: format("bindgen: {} function(s) -> {}\n", c.fns.len() as i32, out_path),
        err_msg: err_msg,
    };
}

// Work-stealing context for parallel multi-header bindgen execution under shared target config `env`.
struct BgParCtx {
    jobs: *const Vector<Job>,
    link: *const String,
    incs: *const Vector<String>,
    froms: *const Vector<String>,
    env: *const ct::CTarget,
    out: *mut BgJobResult,
    next: atm::Atomic<usize>,
    n: usize,
}

fn bg_worker(ctx: *const BgParCtx) {
    let link = unsafe (*(*ctx).link).as_str();
    loop {
        let i = unsafe (*ctx).next.fetch_add(1, atm::MemoryOrder::Relaxed);
        if i >= unsafe (*ctx).n {
            return;
        }
        let jb = unsafe (*(*ctx).jobs).at(i);
        let incs = unsafe &*(*ctx).incs;
        let froms = unsafe &*(*ctx).froms;
        let env = unsafe &*(*ctx).env;
        let res = run_one_buf(&jb.path, &jb.out, link, &jb.spelling, incs, froms, env);
        unsafe *((*ctx).out + i) = res;
    }
}

/// Run `super-c bindgen` on the requested header under the target C environment.
/// Errors: returns 1 on preprocessing, parsing, or output write failure; 0 on success.
pub(package) fn run(
    paths: &Vector<String>,
    out_path: str,
    link: str,
    spelling_in: str,
    incs: &Vector<String>,
    froms: &Vector<String>,
    cflags: &Vector<String>,
    target: i32,
    arch: i32,
    sysroot: str,
    worker_jobs: u32,
) i32 {
    let mut env = ct::CTarget::new();
    if !ct::c_target(target, arch, sysroot, &mut env) {
        return 1;
    }
    let mut flags = String::new();
    push_c_env(&mut flags, target);
    flags.push_byte(b' ');
    for i in 0..cflags.len() {
        flags.push_string(&cflags[i]);
        flags.push_byte(b' ');
    }
    if !ct::apply_c_flags(&flags, &mut env) {
        return 1;
    }
    let out_is_file = out_path.ends_with(".spc");
    let out_dir = if out_is_file {
        ""
    } else {
        out_path
    };
    let mut jobs = Vector::<Job>::new();
    let mut rc: i32 = 0;
    for i in 0..paths.len() {
        let p = paths[i].as_str();
        let isdir = is_dir(p);
        if isdir {
            if out_dir.len() == 0 {
                unsafe stdio::fputs(
                    "super-c: bindgen over a directory needs '-o <dir>' to write into\n".ptr() as *const char,
                    stdio::stderr(),
                );
                rc = 1;
                break;
            }
            if !walk_headers(p, "", out_dir, &mut jobs) {
                rc = 1;
            }
            continue;
        }
        let mut sp = String::from_str(spelling_in);
        if sp.len() == 0 {
            sp.push_str(p);
        }
        let mut o = String::new();
        if out_is_file {
            o.push_str(out_path);
        } else if out_dir.len() != 0 {
            let mut leaf = String::new();
            module_stem(p, &mut leaf);
            leaf.push_str(".spc");
            let full = join_path(out_dir, &leaf);
            o.push_string(&full);
        }
        jobs.push(Job { path: String::from_str(p), spelling: sp, out: o });
    }
    if jobs.len() > 1 && out_is_file {
        unsafe stdio::fputs(
            "super-c: '-o <file>.spc' takes one header; name a directory for several\n".ptr() as *const char,
            stdio::stderr(),
        );
        rc = 1;
    } else if jobs.len() > 1 && out_dir.len() == 0 {
        unsafe stdio::fputs(
            "super-c: several headers need '-o <dir>' to write into\n".ptr() as *const char,
            stdio::stderr(),
        );
        rc = 1;
    } else if jobs.len() > 1 && worker_jobs > 1 {
        let n = jobs.len();
        for i in 0..n {
            let od = dir_part(&jobs[i].out);
            if od.len() != 0 {
                let _ = fs::mkdir_all(od);
            }
        }
        let mut nw = worker_jobs as usize;
        if nw > n {
            nw = n;
        }
        let mut results = Vector::<BgJobResult>::with_capacity(n);
        for _ in 0..n {
            results.push(BgJobResult { rc: 0, out_msg: String::new(), err_msg: String::new() });
        }
        let link_s = String::from_str(link);
        let ctx = BgParCtx {
            jobs: &jobs,
            link: &link_s,
            incs: incs,
            froms: froms,
            env: &env,
            out: results.index_mut(0),
            next: atm::Atomic::<usize>::new(0),
            n: n,
        };
        prt::set_stack_size(8usize << 20);
        prt::set_worker_count(nw);
        let wg = psy::WaitGroup::new();
        let ctx_addr = ((&ctx) as *const BgParCtx) as usize;
        for _ in 1..nw {
            wg.add(1);
            let wgc = wg.clone();
            launch || {
                bg_worker(ctx_addr as *const BgParCtx);
                wgc.done();
            };
        }
        bg_worker(&ctx);
        wg.wait_masked();
        prt::shutdown();
        for i in 0..n {
            let r = results.at(i);
            if r.out_msg.len() != 0 {
                let _ = unsafe stdio::fwrite(r.out_msg.as_ptr(), 1, r.out_msg.len(), stdio::stdout());
            }
            if r.err_msg.len() != 0 {
                let _ = unsafe stdio::fwrite(r.err_msg.as_ptr(), 1, r.err_msg.len(), stdio::stderr());
            }
            if r.rc != 0 {
                rc = 1;
            }
        }
        unsafe stdio::fprintf(
            stdio::stdout(),
            "bindgen: %d header(s) -> %.*s\n".ptr() as *const char,
            jobs.len() as i32,
            out_dir.len() as i32,
            out_dir.ptr(),
        );
    } else {
        for i in 0..jobs.len() {
            let od = dir_part(&jobs[i].out);
            if od.len() != 0 {
                let _ = fs::mkdir_all(od);
            }
            if run_one(&jobs[i].path, &jobs[i].out, link, &jobs[i].spelling, incs, froms, &env) != 0 {
                rc = 1;
            }
        }
        if jobs.len() > 1 {
            unsafe stdio::fprintf(
                stdio::stdout(),
                "bindgen: %d header(s) -> %.*s\n".ptr() as *const char,
                jobs.len() as i32,
                out_dir.len() as i32,
                out_dir.ptr(),
            );
        }
    }
    return rc;
}

extend Lexer {
    fn skip_noise(self: &mut Self) {
        loop {
            if self.kind != TK_IDENT {
                return;
            }
            let t = self.text();
            if noise_call(t) {
                let attr = t == "__attribute__" || t == "__attribute";
                self.advance();
                if attr {
                    self.skip_attr();
                } else {
                    self.skip_group(b'(', b')');
                }
                continue;
            }
            if noise_word(t) {
                self.advance();
                continue;
            }
            return;
        }
    }

    fn skip_attr(self: &mut Self) {
        if !self.at_punct(b'(') {
            return;
        }
        let mut depth: i32 = 0;
        loop {
            if self.kind == TK_EOF {
                return;
            }
            if self.at_punct(b'(') {
                depth = depth + 1;
            } else if self.at_punct(b')') {
                depth = depth - 1;
                if depth == 0 {
                    self.advance();
                    return;
                }
            } else if self.kind == TK_IDENT {
                let t = self.text();
                self.lay_attr = self.lay_attr || t == "packed" || t == "__packed__" || t == "aligned" || t == "__aligned__";
                self.a_packed = self.a_packed || t == "packed" || t == "__packed__";
                if t == "aligned" || t == "__aligned__" {
                    self.advance();
                    if !self.at_punct(b'(') {
                        self.a_unknown = true;
                        continue;
                    }
                    self.advance();
                    let n = if self.kind == TK_NUM {
                        int_literal(self.text())
                    } else {
                        -1i64
                    };
                    if n <= 0 {
                        self.a_unknown = true;
                    } else if n as u32 > self.a_align {
                        self.a_align = n as u32;
                    }
                    depth = depth + 1;
                    continue;
                }
                let bytes = t == "vector_size" || t == "__vector_size__";
                let lanes = t == "neon_vector_type" || t == "__neon_vector_type__" || t == "neon_polyvector_type" || t == "ext_vector_type";
                if bytes || lanes {
                    self.advance();
                    if self.at_punct(b'(') {
                        self.advance();
                        if self.kind == TK_NUM {
                            let n = int_literal(self.text());
                            if n > 0 {
                                self.vec = if bytes {
                                    n
                                } else {
                                    -n
                                };
                            }
                        }
                        depth = depth + 1;
                    }
                    continue;
                }
            }
            self.advance();
        }
    }

    fn parse_enum_body(self: &mut Self, c: &mut Collected, tag: str, dump: str) {
        let mut e = EnumDef { tag: String::from_str(tag), vals: Vector::<EnumVal>::new(), ok: true, mine: c.cur_mine };
        self.advance();
        let mut next: i64 = 0;
        let mut known = true;
        loop {
            self.skip_noise();
            if self.kind == TK_EOF || self.at_punct(b'}') {
                break;
            }
            if self.at_punct(b',') {
                self.advance();
                continue;
            }
            if self.kind != TK_IDENT {
                e.ok = false;
                self.advance();
                continue;
            }
            let nm = String::from_str(self.text());
            self.advance();
            self.skip_noise();
            if self.at_punct(b'=') {
                self.advance();
                self.skip_noise();
                let vstart = self.start;
                let mut vend = self.start;
                let mut par: i32 = 0;
                loop {
                    if self.kind == TK_EOF {
                        break;
                    }
                    if par == 0 && (self.at_punct(b',') || self.at_punct(b'}')) {
                        break;
                    }
                    if self.at_punct(b'(') {
                        par = par + 1;
                    } else if self.at_punct(b')') {
                        par = par - 1;
                    }
                    vend = self.end;
                    self.advance();
                }
                let v = ce_eval(self.src.slice(vstart, vend), c, &e, dump, 0);
                known = v.is_some();
                next = v.unwrap_or(0);
            }
            if known {
                e.vals.push(EnumVal { name: nm, value: next });
            }
            if next == I64_MAX {
                known = false;
            } else {
                next = next + 1;
            }
            self.skip_noise();
            if !self.at_punct(b',') && !self.at_punct(b'}') {
                e.ok = false;
                break;
            }
        }
        while self.kind != TK_EOF && !self.at_punct(b'}') {
            self.advance();
        }
        if self.at_punct(b'}') {
            self.advance();
        }
        if e.vals.len() == 0 {
            e.ok = false;
        }
        c.enums.push(e);
    }

    fn parse_record_body(self: &mut Self, c: &mut Collected, tag: str, is_union: bool, dump: str) {
        let mut r = Record {
            tag: String::from_str(tag),
            fields: Vector::<Field>::new(),
            is_union: is_union,
            ok: true,
            mine: c.cur_mine,
        };
        let la0 = self.lay_attr;
        self.lay_attr = false;
        self.rec_depth += 1;
        self.advance();
        loop {
            self.skip_noise();
            if self.kind == TK_EOF {
                break;
            }
            let before = self.pos;
            if self.at_punct(b'}') {
                self.advance();
                break;
            }
            if self.at_punct(b';') {
                self.advance();
                continue;
            }
            let mut td = false;
            let mut bc = false;
            let mut st = false;
            let base = self.parse_specs(c, &mut td, &mut bc, &mut st, dump);
            loop {
                let mut nm = String::new();
                let mut isfn = false;
                let mut va = false;
                let mut ps = Vector::<Param>::new();
                let mut adim: i64 = -1;
                let ty = self.parse_declarator(
                    c,
                    &base,
                    bc,
                    &mut nm,
                    &mut isfn,
                    &mut ps,
                    &mut va,
                    false,
                    &mut adim,
                    dump,
                );

                if self.at_punct(b':') {
                    r.bitf = true;
                    self.advance();
                    let w = if self.kind == TK_NUM {
                        int_literal(self.text())
                    } else {
                        -1i64
                    };
                    if self.kind == TK_NUM {
                        self.advance();
                    }
                    if w < 0 || w > 64 || isfn || !ty.ok || adim != -1 || ty.ptr != 0 {
                        r.ok = false;
                    } else {
                        r.fields.push(Field { name: String::from_str(&nm), ty: ty.base.clone(), bits: w as i32 });
                    }
                } else if nm.len() == 0 && !isfn && ty.ok && adim == -1 && ty.ptr == 0 && ty.base.as_str().starts_with(
                    "__sc_anon_",
                ) {
                    r.fields.push(Field { name: String::new(), ty: ty.base.clone(), bits: -1 });
                    r.anon = true;
                } else if nm.len() == 0 || isfn || !ty.ok || adim == -2 {
                    r.ok = false;
                } else {
                    let mut rt = String::new();
                    if adim >= 0 || adim == -3 {
                        rt.push_byte(b'[');
                        ty.render(&mut rt);
                        rt.format_into("; {}]", pick(adim == -3, 0i64, adim));
                    } else {
                        ty.render(&mut rt);
                    }
                    r.fields.push(Field { name: String::from_str(&nm), ty: rt, bits: -1 });
                }
                self.skip_noise();
                if self.at_punct(b',') {
                    self.advance();
                    continue;
                }
                break;
            }

            if self.at_punct(b';') {
                self.advance();
            }
            if self.pos == before && self.kind != TK_EOF {
                r.ok = false;
                self.advance();
            }
        }
        if r.fields.len() == 0 {
            r.ok = false;
        }
        r.attr = self.lay_attr || self.pack_unknown;
        if self.pack.len() != 0 {
            let v = ce_cv(&self.pack, c, null, dump, 0);
            let n = if v.is_some() {
                cv_pat(v.unwrap())
            } else {
                0u64
            };
            if n == 0 || n > 16 || (n & n - 1) != 0 {
                r.attr = true;
            } else {
                r.pack = n as u32;
            }
        }
        self.lay_attr = la0 || self.lay_attr;
        self.rec_depth -= 1;
        c.records.push(r);
    }

    // Parse a C declaration-specifier sequence (storage classes, qualifiers, built-in integer/float
    // combinations, `struct`/`union`/`enum` definitions, and typedef names) into a normalized `CType`,
    // setting `is_typedef`, `base_const`, and `is_static` flags for the enclosing declarator parser.
    fn parse_specs(
        self: &mut Self,
        c: &mut Collected,
        is_typedef: &mut bool,
        base_const: &mut bool,
        is_static: &mut bool,
        dump: str,
    ) CType {
        let mut ty = ctype_new();
        let mut signed = true;
        let mut explicit_sign = false;
        let mut longs: i32 = 0;
        let mut shorts: i32 = 0;
        let mut prim = String::new();
        let mut named = false;
        *is_typedef = false;
        *base_const = false;
        *is_static = false;
        loop {
            self.skip_noise();
            if self.kind != TK_IDENT {
                break;
            }
            let t = self.text();
            if t == "typedef" {
                *is_typedef = true;
                self.advance();
                continue;
            }
            if t == "const" {
                *base_const = true;
                self.advance();
                continue;
            }
            if t == "static" || t == "extern" || t == "register" || t == "auto" || t == "__thread" || t == "_Thread_local" {
                if t == "static" {
                    *is_static = true;
                }
                if t == "extern" {
                    c.saw_extern = true;
                }
                self.advance();
                continue;
            }
            if t == "unsigned" || t == "signed" || t == "__signed" || t == "__signed__" {
                signed = t != "unsigned";
                explicit_sign = true;
                self.advance();
                continue;
            }
            if t == "long" {
                longs = longs + 1;
                self.advance();
                continue;
            }
            if t == "short" {
                shorts = shorts + 1;
                self.advance();
                continue;
            }
            if t == "void" || t == "char" || t == "int" || t == "float" || t == "double" || t == "_Bool" {
                prim.clear();
                prim.push_str(t);
                self.advance();
                continue;
            }
            if t == "struct" || t == "union" || t == "enum" {
                let is_enum = t == "enum";
                let is_union = t == "union";
                self.advance();
                self.a_packed = false;
                self.a_align = 0;
                self.a_unknown = false;
                self.skip_noise();
                let mut tag = String::new();
                if self.kind == TK_IDENT {
                    tag.push_str(self.text());
                    self.advance();
                    self.skip_noise();
                }
                let lead = (self.a_packed, self.a_align, self.a_unknown);
                let mut defined = false;
                if self.at_punct(b'{') {
                    defined = true;
                    let anon = !is_enum && tag.len() == 0 && self.rec_depth != 0;
                    if anon {
                        tag.format_into("__sc_anon_{}", self.anon_n);
                        self.anon_n += 1;
                    }
                    if is_enum {
                        self.parse_enum_body(c, &tag, dump);
                    } else {
                        self.parse_record_body(c, &tag, is_union, dump);
                        self.a_packed = lead.0;
                        self.a_align = lead.1;
                        self.a_unknown = lead.2;
                        self.skip_noise();
                        let last = c.records.len() - 1;
                        let r = c.records.index_mut(last);
                        r.packed = self.a_packed;
                        r.aligned = self.a_align;
                        r.attr = r.attr || self.a_unknown;
                    }
                    if anon {
                        let last = c.records.len() - 1;
                        c.records.index_mut(last).mine = false;
                    }
                }
                if is_enum {
                    if tag.len() == 0 && defined {
                        c.pending_agg = c.enums.len() as i32 - 1;
                        c.pending_is_enum = true;
                        ty.ok = false;
                    } else if tag.len() != 0 && c.enum_emitted(&tag) {
                        ty.base.push_string(&tag);
                    } else {
                        ty.base.push_str("i32");
                    }
                } else if tag.len() != 0 {
                    ty.base.push_string(&tag);
                    c.note_opaque(&tag);
                } else if defined {
                    c.pending_agg = c.records.len() as i32 - 1;
                    c.pending_is_enum = false;
                    ty.ok = false;
                } else {
                    ty.ok = false;
                }
                named = true;
                break;
            }
            if named || prim.len() != 0 || longs > 0 || shorts > 0 || explicit_sign {
                break;
            }
            if wellknown(t, &mut ty.base) {
                named = true;
                self.advance();
                break;
            }
            let ai = c.alias_of(t);
            if ai >= 0 {
                let mut sub = String::new();
                let opaque = c.aliases.at(ai as usize).opaque;
                if opaque {
                    sub.push_str(&c.aliases.at(ai as usize).name);
                } else {
                    sub.push_str(&c.aliases.at(ai as usize).sub);
                }
                ty.base.push_string(&sub);
                if opaque {
                    c.note_opaque(&sub);
                }
                if !c.aliases.at(ai as usize).ok {
                    ty.ok = false;
                }
            } else {
                ty.ok = false;
                ty.base.push_str(t);
            }
            named = true;
            self.advance();
            break;
        }
        if !named {
            switch prim.as_str() {
                "void" => ty.base.push_str("void"),
                "float" => ty.base.push_str("f32"),
                "double" => {
                    if longs > 0 {
                        ty.ok = false;
                    }
                    ty.base.push_str("f64");
                },
                "char" => {
                    if explicit_sign {
                        int_name(1, signed, &mut ty.base);
                    } else {
                        ty.base.push_str("char");
                    }
                },
                "_Bool" => ty.base.push_str("bool"),
                p => {
                    if p == "int" || longs > 0 || shorts > 0 || explicit_sign {
                        let b = pick(
                            shorts > 0,
                            c.widths.short_b,
                            pick(longs == 1, c.widths.long_b, pick(longs > 1, c.widths.llong_b, c.widths.int_b)),
                        );
                        int_name(b, signed, &mut ty.base);
                    } else {
                        ty.ok = false;
                    }
                },
            }
        }
        return ty;
    }

    fn parse_declarator(
        self: &mut Self,
        c: &mut Collected,
        base: &CType,
        base_const: bool,
        name: &mut String,
        is_fn: &mut bool,
        params: &mut Vector<Param>,
        variadic: &mut bool,
        decay: bool,
        arr_len: &mut i64,
        dump: str,
    ) CType {
        let mut ty = base.clone();
        if base_const {
            ty.qual = ty.qual | 1u32;
        }
        *is_fn = false;
        *variadic = false;
        *arr_len = -1;
        loop {
            self.skip_noise();
            if !self.at_punct(b'*') {
                break;
            }
            self.advance();
            if ty.ptr + 1 >= MAX_PTR {
                ty.ok = false;
                ty.ptr = MAX_PTR - 1;
            } else {
                ty.ptr = ty.ptr + 1;
            }
            self.skip_noise();
            while self.kind == TK_IDENT && self.text() == "const" {
                ty.qual = ty.qual | 1u32 << ty.ptr as u32;
                self.advance();
                self.skip_noise();
            }
        }
        self.skip_noise();
        let mut fnptr = false;
        if self.at_punct(b'(') {
            let save = self.pos;
            let sk = self.kind;
            let ss = self.start;
            let se = self.end;
            self.advance();
            self.skip_noise();
            if self.at_punct(b'*') {
                fnptr = true;
                self.advance();
                self.skip_noise();
                if self.kind == TK_IDENT {
                    name.push_str(self.text());
                    self.advance();
                }
                self.skip_noise();
                if self.at_punct(b')') {
                    self.advance();
                }
            } else {
                self.pos = save;
                self.kind = sk;
                self.start = ss;
                self.end = se;
            }
        } else if self.kind == TK_IDENT {
            name.push_str(self.text());
            self.advance();
        }
        self.skip_noise();
        if self.at_punct(b'(') {
            let mut ps = Vector::<Param>::new();
            let mut va = false;
            self.parse_params(c, &mut ps, &mut va, dump);
            if fnptr {
                let mut sig = String::from_str("fn(");
                let mut ok = ty.ok && !va;
                for i in 0..ps.len() {
                    if i != 0 {
                        sig.push_str(", ");
                    }
                    sig.push_string(&ps[i].ty);
                    if ps[i].ty.as_str() == "?" {
                        ok = false;
                    }
                }
                sig.push_str(") ");
                ty.render(&mut sig);
                let mut out = ctype_new();
                out.ok = ok;
                out.fnsig.push_string(&sig);
                return out;
            }
            *is_fn = true;
            *variadic = va;
            *params = ps;
        }
        let mut first = true;
        while self.at_punct(b'[') {
            if decay {
                self.skip_group(b'[', b']');
                if ty.ptr + 1 >= MAX_PTR {
                    ty.ok = false;
                } else {
                    ty.ptr = ty.ptr + 1;
                }
                continue;
            }
            self.advance();
            let s0 = self.start;
            let mut nest: u32 = 0;
            while self.kind != TK_EOF && (nest != 0 || !self.at_punct(b']')) {
                if self.at_punct(b'[') {
                    nest += 1;
                } else if self.at_punct(b']') {
                    nest -= 1;
                }
                self.advance();
            }
            let v = if self.kind == TK_EOF {
                -1i64
            } else if self.start == s0 {
                -3i64
            } else {
                ce_eval(self.src.slice(s0, self.start), c, null, dump, 0).unwrap_or(-1)
            };
            let n = pick(v < 0 && v != -3, -2i64, v);
            if self.at_punct(b']') {
                self.advance();
            }
            if first {
                *arr_len = n;
            } else {
                *arr_len = -2;
            }
            first = false;
        }
        return ty;
    }

    fn parse_params(self: &mut Self, c: &mut Collected, out: &mut Vector<Param>, variadic: &mut bool, dump: str) {
        self.advance();
        let mut idx: i32 = 0;
        loop {
            self.skip_noise();
            if self.kind == TK_EOF || self.at_punct(b')') {
                break;
            }
            if self.kind == TK_PUNCT && self.text() == "..." {
                *variadic = true;
                self.advance();
                continue;
            }
            if self.at_punct(b',') {
                self.advance();
                continue;
            }
            let mut td = false;
            let mut bc = false;
            let mut st = false;
            let base = self.parse_specs(c, &mut td, &mut bc, &mut st, dump);
            let mut nm = String::new();
            let mut isfn = false;
            let mut va2 = false;
            let mut sub = Vector::<Param>::new();
            let mut adim: i64 = -1;
            let ty = self.parse_declarator(c, &base, bc, &mut nm, &mut isfn, &mut sub, &mut va2, true, &mut adim, dump);

            let void_only = nm.len() == 0 && ty.ptr == 0 && ty.fnsig.len() == 0 && ty.base.as_str() == "void";
            if !void_only {
                let mut rendered = String::new();
                ty.render(&mut rendered);
                let mut pname = String::new();
                if nm.len() != 0 {
                    safe_name(&nm, &mut pname);
                } else {
                    pname.format_into("a{}", idx);
                }
                if !ty.ok {
                    rendered.clear();
                    rendered.push_str("?");
                }
                out.push(Param { name: pname, ty: rendered });
                idx = idx + 1;
            }

            self.skip_noise();
            if self.at_punct(b',') {
                self.advance();
            } else if !self.at_punct(b')') {
                break;
            }
        }
        if self.at_punct(b')') {
            self.advance();
        }
    }

    fn parse_unit(self: &mut Self, c: &mut Collected, want: str, extra: &Vector<String>, dump: str) {
        let mut here = String::new();
        let mut mine = false;
        loop {
            self.skip_noise();
            if self.kind == TK_EOF {
                return;
            }
            if self.at_punct(b';') {
                self.advance();
                continue;
            }
            if self.at_punct(b'{') {
                self.skip_group(b'{', b'}');
                continue;
            }
            if self.kind != TK_IDENT {
                self.advance();
                continue;
            }
            if here.as_str() != self.file.as_str() {
                here.clear();
                here.push_str(&self.file);
                mine = same_origin(&here, want, extra);
            }
            c.cur_mine = mine;
            c.pending_agg = -1;
            c.saw_extern = false;
            self.vec = 0;
            let mut td = false;
            let mut bc = false;
            let mut st = false;
            let base = self.parse_specs(c, &mut td, &mut bc, &mut st, dump);
            loop {
                let mut nm = String::new();
                let mut isfn = false;
                let mut va = false;
                let mut ps = Vector::<Param>::new();
                let mut adim: i64 = -1;
                let ty = self.parse_declarator(
                    c,
                    &base,
                    bc,
                    &mut nm,
                    &mut isfn,
                    &mut ps,
                    &mut va,
                    false,
                    &mut adim,
                    dump,
                );
                let mut keep = nm.len() != 0 && !td && !st && isfn && mine && ty.ok;
                for i in 0..ps.len() {
                    if ps[i].ty.as_str() == "?" {
                        keep = false;
                    }
                }
                if nm.len() != 0 && td && self.vec != 0 && ty.ptr == 0 && !isfn && adim == -1 {
                    c.record_vector(&nm, &ty, self.vec);
                } else if nm.len() != 0 && td && adim == -1 {
                    c.record_typedef(&nm, &ty, isfn);
                }
                if nm.len() != 0 && isfn && st {
                    c.statics.insert(String::from_str(&nm));
                }
                if !keep && !td && !st && !isfn && mine && ty.ok && c.saw_extern && nm.len() != 0 && adim == -1 {
                    let mut vt = String::new();
                    ty.render(&mut vt);
                    let wr = ty.fnsig.len() != 0 || !ty.qual_at(ty.ptr);
                    c.globals.push(ConstDef { name: String::from_str(&nm), ty: vt, value: String::new(), mutable: wr });
                }
                let key = String::from_str(&nm);
                if c.all_protos && !isfn && !td && !st && c.saw_extern && nm.len() != 0 && !c.objs.contains_key(&key) {
                    let mut ot = String::new();
                    if ty.ok && adim == -1 {
                        ty.render(&mut ot);
                    } else {
                        ot.push_str("?");
                    }
                    c.objs.insert(key.clone(), ot);
                }
                if c.all_protos && isfn && !td && nm.len() != 0 && !c.proto_ix.contains_key(&key) {
                    let mut ret = String::new();
                    if ty.ok {
                        ty.render(&mut ret);
                    } else {
                        ret.push_str("?");
                    }
                    let mut tys = Vector::<Param>::with_capacity(ps.len());
                    for q in 0..ps.len() {
                        tys.push(Param { name: String::new(), ty: ps[q].ty.clone() });
                    }
                    c.proto_ix.insert(key, c.protos.len() as u32);
                    c.protos.push(FnDecl { name: String::from_str(&nm), params: tys, ret: ret, variadic: va });
                }
                if keep {
                    let mut ret = String::new();
                    ty.render(&mut ret);
                    c.fns.push(FnDecl { name: String::from_str(&nm), params: ps, ret: ret, variadic: va });
                } else {
                    if isfn && mine && !td && !st && nm.len() != 0 {
                        c.skipped = c.skipped + 1;
                    }
                }

                self.skip_noise();
                if self.at_punct(b',') {
                    self.advance();
                    continue;
                }
                break;
            }

            if self.at_punct(b'{') {
                self.skip_group(b'{', b'}');
            } else if self.at_punct(b';') {
                self.advance();
            } else if self.kind != TK_EOF {
                self.advance();
            }
        }
    }
}

extend Collected {
    const fn new() Collected {
        return Collected { widths: Widths { short_b: 2, int_b: 4, long_b: 8, llong_b: 8, ptr_b: 8 }, pending_agg: -1 };
    }

    const fn alias_of(self: &Collected, name: str) i32 {
        let key = String::from_str(name);
        return switch self.alias_ix.get(&key) {
            Some(i) => (*i) as i32,
            None => -1,
        };
    }

    fn push_alias(self: &mut Collected, a: Alias) {
        self.alias_ix.insert(a.name.clone(), self.aliases.len() as u32);
        self.aliases.push(a);
    }

    fn index_macros(self: &mut Collected, dump: str) {
        let n = dump.len();
        let mut i: usize = 0;
        while i < n {
            let mut e: usize = 0;
            let line = line_at(dump, i, &mut e);
            let off = i;
            i = e + 1;
            if !line.starts_with("#define ") {
                continue;
            }
            let mut k: usize = 8;
            while k < line.len() && line.byte_at(k) != b' ' && line.byte_at(k) != b'(' {
                k = k + 1;
            }
            if k == 8 || k >= line.len() || line.byte_at(k) != b' ' {
                continue;
            }
            let name = String::from_str(line.slice(8, k));
            if self.macros.contains_key(&name) {
                continue;
            }
            let mut a = k;
            while a < line.len() && line.byte_at(a) == b' ' {
                a = a + 1;
            }
            self.macros.insert(name, (off + a) as u64 << 32 | (off + line.len()) as u64);
        }
    }

    fn macro_value(self: &Collected, dump: str, name: str, out: &mut String) bool {
        let key = String::from_str(name);
        return switch self.macros.get(&key) {
            Some(v) => {
                out.push_str(dump.slice((*v >> 32) as usize, (*v & 0xFFFFFFFFu64) as usize));
                true
            },
            None => false,
        };
    }

    fn note_opaque(self: &mut Collected, name: str) {
        let key = String::from_str(name);
        if !self.opaque_set.contains(&key) {
            self.opaques.push(key.clone());
            self.opaque_set.insert(key);
        }
    }

    const fn record_of(self: &Self, tag: str) i32 {
        for i in 0..self.records.len() {
            if self.records[i].tag.as_str() == tag {
                return i as i32;
            }
        }
        return -1;
    }

    fn record_vector(self: &mut Self, name: str, ty: &CType, vec: i64) {
        if self.alias_of(name) >= 0 {
            return;
        }
        let mut el = String::new();
        ty.render(&mut el);
        for _ in 0..self.aliases.len() + 1 {
            let ai = self.alias_of(&el);
            if ai < 0 || self.aliases[ai as usize].opaque {
                break;
            }
            el = self.aliases[ai as usize].sub.clone();
        }
        let e = if el.as_str() == "char" {
            "i8"
        } else {
            el.as_str()
        };
        let eb: i64 = switch e {
            "i8" | "u8" => 1,
            "i16" | "u16" => 2,
            "i32" | "u32" | "f32" => 4,
            "i64" | "u64" | "f64" => 8,
            _ => 0,
        };
        let lanes = if vec > 0 && eb != 0 {
            vec / eb
        } else {
            -vec
        };
        let ok = eb != 0 && lanes >= 1 && (lanes & lanes - 1) == 0;
        let sub = if ok {
            format("{}x{}", e, lanes)
        } else {
            String::from_str("?")
        };
        self.push_alias(Alias { name: String::from_str(name), sub: sub, opaque: false, ok: ok });
    }

    fn record_typedef(self: &mut Self, name: str, ty: &CType, is_fn: bool) {
        let pend = self.pending_agg;
        let pend_enum = self.pending_is_enum;
        self.pending_agg = -1;
        if is_fn || self.alias_of(name) >= 0 {
            return;
        }
        if pend >= 0 && ty.ptr == 0 && ty.fnsig.len() == 0 {
            let idx = pend as usize;
            if pend_enum && idx < self.enums.len() && self.enums[idx].tag.len() == 0 {
                self.enums[idx].tag.push_str(name);
                self.enums[idx].tagless = true;
                self.push_alias(
                    Alias { name: String::from_str(name), sub: String::from_str(name), opaque: true, ok: true },
                );
                return;
            }
            if !pend_enum && idx < self.records.len() && self.records[idx].tag.len() == 0 {
                self.records[idx].tag.push_str(name);
                self.records[idx].tagless = true;
                self.push_alias(
                    Alias { name: String::from_str(name), sub: String::from_str(name), opaque: true, ok: true },
                );
                return;
            }
        }
        let mut sub = String::new();
        ty.render(&mut sub);
        let opaque = ty.ptr == 0 && ty.fnsig.len() == 0 && sub.as_str() == name;
        self.push_alias(Alias { name: String::from_str(name), sub: sub, opaque: opaque, ok: ty.ok || opaque });
    }

    const fn opaque_used(self: &Self, name: str) bool {
        for i in 0..self.fns.len() {
            let f = self.fns.at(i);
            if type_mentions(&f.ret, name) {
                return true;
            }
            for j in 0..f.params.len() {
                if type_mentions(&f.params[j].ty, name) {
                    return true;
                }
            }
        }
        for i in 0..self.records.len() {
            let r = self.records.at(i);
            if !r.mine || !r.ok || r.tag.len() == 0 {
                continue;
            }
            for j in 0..r.fields.len() {
                if type_mentions(&r.fields[j].ty, name) {
                    return true;
                }
            }
        }
        for i in 0..self.globals.len() {
            if type_mentions(&self.globals[i].ty, name) {
                return true;
            }
        }
        return false;
    }

    const fn record_emitted(self: &Self, tag: str) bool {
        let ri = self.record_of(tag);
        if ri < 0 {
            return false;
        }
        let r = self.records.at(ri as usize);
        return r.mine && r.ok;
    }

    const fn enum_emitted(self: &Self, tag: str) bool {
        for i in 0..self.enums.len() {
            if self.enums[i].tag.as_str() == tag {
                return self.enums[i].mine && self.enums[i].ok;
            }
        }
        return false;
    }

    const fn name_taken(self: &Self, upto: usize, name: str) bool {
        for i in 0..self.fns.len() {
            if self.fns[i].name.as_str() == name {
                return true;
            }
        }
        for i in 0..upto {
            if self.consts[i].name.as_str() == name {
                return true;
            }
        }
        for i in 0..self.records.len() {
            if self.records[i].tag.as_str() == name && self.record_emitted(name) {
                return true;
            }
        }
        for i in 0..self.enums.len() {
            if self.enums[i].tag.as_str() == name && self.enum_emitted(name) {
                return true;
            }
        }
        return false;
    }

    fn collect_consts(self: &mut Self, header: str, dump: str) {
        for i in 0..self.enums.len() {
            if !self.enums[i].mine || !self.enums[i].ok || self.enums[i].tag.len() != 0 {
                continue;
            }
            for j in 0..self.enums[i].vals.len() {
                let mut cd = ConstDef { name: String::new(), ty: String::from_str("i32"), value: String::new() };
                cd.name.push_str(&self.enums[i].vals[j].name);
                cd.value.format_into("{}", self.enums[i].vals[j].value);
                if !self.name_taken(self.consts.len(), &cd.name) {
                    self.consts.push(cd);
                }
            }
        }
        let mut names = Vector::<String>::new();
        if let Some(src) = loader::read_file(header) {
            header_macro_names(&src, &mut names);
        }
        for i in 0..names.len() {
            let mut raw = String::new();
            if self.macro_value(dump, &names[i], &mut raw) {
                let mut cd = ConstDef { name: String::new(), ty: String::new(), value: String::new() };
                let ok = macro_const(&names[i], &raw, self, dump, &mut cd) && !self.name_taken(
                    self.consts.len(),
                    &names[i],
                );
                if ok {
                    self.consts.push(cd);
                }
            }
        }
    }

    fn demote_opaque_holders(self: &mut Self) {
        self.demote_records();
        let mut i = self.fns.len();
        while i > 0 {
            i -= 1;
            let mut bad = self.opaque_value(&self.fns[i].ret);
            for j in 0..self.fns[i].params.len() {
                bad = bad || self.opaque_value(&self.fns[i].params[j].ty);
            }
            if bad {
                let _ = self.fns.remove(i);
                self.skipped += 1;
            }
        }
        i = self.globals.len();
        while i > 0 {
            i -= 1;
            if self.opaque_value(&self.globals[i].ty) {
                let _ = self.globals.remove(i);
            }
        }
    }

    const fn opaque_value(self: &Self, ty: str) bool {
        let base = by_value_base(ty);
        return base.len() != 0 && self.opaque_named(base);
    }

    fn demote_records(self: &mut Self) {
        let mut drop = Vector::<usize>::new();
        for i in 0..self.records.len() {
            let r = &self.records[i];
            if r.attr || r.anon || r.bitf || r.packed || r.aligned != 0 || r.pack != 0 && pack_moves(self, r) {
                drop.push(i);
            }
        }
        for i in 0..drop.len() {
            self.records.index_mut(drop[i]).ok = false;
        }
        for _ in 0..self.records.len() + 1 {
            let mut changed = false;
            for i in 0..self.records.len() {
                let r = self.records.at(i);
                if !r.mine || !r.ok {
                    continue;
                }
                let mut holds = false;
                for j in 0..r.fields.len() {
                    if self.opaque_value(&r.fields[j].ty) {
                        holds = true;
                        break;
                    }
                }
                if holds {
                    self.records.index_mut(i).ok = false;
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
        assert(false, "each pass but the last demotes a record");
    }

    const fn opaque_named(self: &Self, name: str) bool {
        if self.record_emitted(name) || self.enum_emitted(name) {
            return false;
        }
        let key = String::from_str(name);
        return self.opaque_set.contains(&key);
    }

    fn emit(self: &Self, spelling: str, link: str, out: &mut String) {
        out.format_into("// Generated by `super-c bindgen {}`; edit the generator's input, not this file.\n", spelling);
        out.push_str(
            "// Raw C bindings: every call requires `unsafe`. A struct this module cannot lay out is an opaque\n",
        );
        out.push_str("// type: use it through a pointer.\n\n");
        let mut loose = false;
        for i in 0..self.consts.len() {
            let cd = self.consts.at(i);
            if int_const(cd) {
                continue;
            }
            out.push_str("pub const ");
            safe_name(&cd.name, out);
            out.format_into(": {} = {};\n", cd.ty.as_str(), cd.value.as_str());
            loose = true;
        }
        if loose {
            out.push_byte(b'\n');
        }
        if link.len() != 0 {
            out.format_into("@link(\"{}\")\n", link);
        }
        out.format_into("extern \"C\" \"{}\" {{\n", spelling);
        let mut first = true;
        for i in 0..self.consts.len() {
            let cd = self.consts.at(i);
            if !int_const(cd) {
                continue;
            }
            pin_keyword(&cd.name, out);
            out.push_str("    pub const ");
            safe_name(&cd.name, out);
            out.format_into(": {} = {};\n", cd.ty.as_str(), cd.value.as_str());
            first = false;
        }
        if !first {
            out.push_byte(b'\n');
            first = true;
        }
        for i in 0..self.opaques.len() {
            let nm = self.opaques[i].as_str();
            if !self.opaque_used(nm) || self.record_emitted(nm) || self.enum_emitted(nm) {
                continue;
            }
            let ai = self.alias_of(nm);
            if !(ai >= 0 && self.aliases.at(ai as usize).opaque) {
                out.format_into("    @import(\"struct {}\")\n", nm);
            }
            out.format_into("    pub type {};\n", nm);
            first = false;
        }
        if !first {
            out.push_byte(b'\n');
        }
        for i in 0..self.enums.len() {
            let e = self.enums.at(i);
            if !e.mine || !e.ok || e.tag.len() == 0 {
                continue;
            }
            if e.tagless {
                out.format_into("    @import(\"{}\")\n", e.tag.as_str());
            }
            out.format_into("    pub enum {} {{\n", e.tag.as_str());
            for j in 0..e.vals.len() {
                out.push_str("        ");
                safe_name(&e.vals[j].name, out);
                out.format_into(" = {},\n", e.vals[j].value);
            }
            out.push_str("    }\n\n");
        }
        for i in 0..self.records.len() {
            let r = self.records.at(i);
            if !r.mine || !r.ok || r.tag.len() == 0 {
                continue;
            }
            let kw = pick(r.is_union, "union", "struct");
            if r.tagless {
                out.format_into("    @import(\"{}\")\n", r.tag.as_str());
            }
            out.format_into("    pub {} {} {{\n", kw, r.tag.as_str());
            for j in 0..r.fields.len() {
                let fname = r.fields[j].name.as_str();
                if keyword(fname) {
                    out.format_into("        @import(\"{}\")\n", fname);
                }
                out.push_str("        pub ");
                safe_name(fname, out);
                out.format_into(": {},\n", r.fields[j].ty.as_str());
            }
            out.push_str("    }\n\n");
        }
        for i in 0..self.globals.len() {
            let g = self.globals.at(i);
            pin_keyword(&g.name, out);
            out.push_str(
                if g.mutable {
                    "    pub static mut "
                } else {
                    "    pub const "
                },
            );
            safe_name(&g.name, out);
            out.format_into(": {};\n", g.ty.as_str());
        }
        if self.globals.len() != 0 {
            out.push_byte(b'\n');
        }
        for i in 0..self.fns.len() {
            let f = self.fns.at(i);
            pin_keyword(&f.name, out);
            out.push_str("    pub fn ");
            safe_name(&f.name, out);
            out.push_byte(b'(');
            for j in 0..f.params.len() {
                if j != 0 {
                    out.push_str(", ");
                }
                out.format_into("{}: {}", f.params[j].name.as_str(), f.params[j].ty.as_str());
            }
            if f.variadic {
                if f.params.len() != 0 {
                    out.push_str(", ");
                }
                out.push_str("...");
            }
            out.format_into(") {};\n", f.ret.as_str());
        }
        out.push_str("}\n");
    }
}
