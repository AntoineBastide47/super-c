// TAPI version-4 `.tbd` stub parser for Apple SDK libraries (`link::macho`).
// Consumes YAML stub bytes and target triples (e.g. `arm64-macos`) and produces zero-copy `Doc`
// records holding `install-name`, exported symbol spans, and re-exported library spans.
// Callers must keep the input byte slice `t` alive while dereferencing spans via `span`.

/// Export symbol name-prefix kinds encoded in `Span.kind`.
pub(package) const E_PLAIN: u8 = 0; /// symbol spelled verbatim
pub(package) const E_OBJC_CLASS: u8 = 1; /// expands to `_OBJC_CLASS_$_` and `_OBJC_METACLASS_$_`
pub(package) const E_OBJC_EH: u8 = 2; /// expands to `_OBJC_EHTYPE_$_`
pub(package) const E_OBJC_IVAR: u8 = 3; /// expands to `_OBJC_IVAR_$_`

/// Zero-copy slice into the `.tbd` input buffer paired with its ObjC/plain prefix tag (`E_*`).
pub(package) struct Span {
    pub(package) at: u32, /// byte offset in input YAML buffer
    pub(package) len: u32,
    pub(package) kind: u8, /// `E_PLAIN`, `E_OBJC_CLASS`, `E_OBJC_EH`, or `E_OBJC_IVAR`
}

extend Span as Copy {}

/// One matching TAPI v4 YAML document extracted by `parse` (install name, exports, re-exports).
pub(package) struct Doc {
    pub(package) install: Span,
    pub(package) exports: Vector<Span>,
    pub(package) reexports: Vector<Span>,
}

const K_OTHER: u8 = 0;
const K_EXPORTS: u8 = 1;
const K_LIBS: u8 = 2;

/// Parse TAPI v4 YAML documents from `t` matching any target in `want` into `docs`.
/// Returns false if `t` is not a valid version-4 stub.
pub(package) fn parse(t: []u8, want: []str, docs: &mut Vector<Doc>) bool {
    let n = t.len();
    let mut p: usize = 0;
    let mut sect = K_OTHER;
    let mut item_ok = false;
    let mut in_doc = false;
    let mut items = Vector::<Span>::new();
    while p < n {
        let ls = p;
        while p < n && t[p] == b' ' {
            p += 1;
        }
        let indent = p - ls;
        if p >= n {
            break;
        }
        if t[p] == b'\n' || t[p] == b'#' {
            skip_line(t, &mut p);
            continue;
        }
        if indent == 0 && starts(t, p, "---") {
            if !starts(t, p, "--- !tapi-tbd") {
                return false;
            }
            docs.push(
                Doc {
                    install: Span { at: 0, len: 0, kind: 0 },
                    exports: Vector::<Span>::new(),
                    reexports: Vector::<Span>::new(),
                },
            );
            in_doc = true;
            sect = K_OTHER;
            skip_line(t, &mut p);
            continue;
        }
        if indent == 0 && starts(t, p, "...") {
            in_doc = false;
            skip_line(t, &mut p);
            continue;
        }
        if !in_doc {
            return false;
        }
        let item = starts(t, p, "- ");
        if item {
            p += 2;
            item_ok = false;
            while p < n && t[p] == b' ' {
                p += 1;
            }
        }
        let ks = p;
        while p < n && t[p] != b':' && t[p] != b'\n' {
            p += 1;
        }
        if p >= n || t[p] != b':' {
            return false;
        }
        // Safety: `ks <= p < t.len()` and YAML keys in TAPI stubs are ASCII bytes within `t`.
        let key = unsafe str::from_raw(t.as_ptr() + ks, p - ks);
        p += 1;
        while p < n && t[p] == b' ' {
            p += 1;
        }
        items.truncate(0);
        if p < n && t[p] == b'[' {
            p += 1;
            if !flow(t, &mut p, &mut items) {
                return false;
            }
        } else if p < n && t[p] != b'\n' {
            items.push(scalar(t, &mut p));
        }
        skip_line(t, &mut p);
        let d = docs.len() - 1;
        if indent == 0 && !item {
            sect = K_OTHER;
            if key == "exports" || key == "reexports" {
                sect = K_EXPORTS;
            } else if key == "reexported-libraries" {
                sect = K_LIBS;
            } else if key == "tbd-version" {
                if items.len() != 1 || span(t, items[0]) != "4" {
                    return false;
                }
            } else if key == "install-name" && items.len() == 1 {
                docs.index_mut(d).install = items[0];
            }
            continue;
        }
        if key == "targets" {
            item_ok = false;
            for i in 0..items.len() {
                let s = span(t, items[i]);
                for w in 0..want.len() {
                    item_ok = item_ok || s == want[w];
                }
            }
            continue;
        }
        if !item_ok {
            continue;
        }
        if sect == K_LIBS && key == "libraries" {
            for i in 0..items.len() {
                docs.index_mut(d).reexports.push(items[i]);
            }
            continue;
        }
        if sect != K_EXPORTS {
            continue;
        }
        let kind = if key == "objc-classes" {
            E_OBJC_CLASS
        } else if key == "objc-eh-types" {
            E_OBJC_EH
        } else if key == "objc-ivars" {
            E_OBJC_IVAR
        } else if key == "symbols" || key == "weak-symbols" || key == "thread-local-symbols" {
            E_PLAIN
        } else {
            continue;
        };
        for i in 0..items.len() {
            let mut s = items[i];
            s.kind = kind;
            // `$ld$` symbols are legacy linker directives for older deployment targets, not bindable exports.
            if !span(t, s).starts_with("$ld$") {
                docs.index_mut(d).exports.push(s);
            }
        }
    }
    return true;
}

/// View byte span `s` inside source buffer `t` as a borrowed `str`.
pub(package) const fn span<'a>(t: Slice<'a, u8>, s: Span) str<'a> {
    // Safety: `s` was produced by `scalar` over `t`, so `s.at + s.len <= t.len()` and bytes are UTF-8.
    return unsafe str::from_raw(t.as_ptr() + s.at as usize, s.len as usize);
}

const fn starts(t: []u8, p: usize, s: str) bool {
    if p + s.len() > t.len() {
        return false;
    }
    for i in 0..s.len() {
        if t[p + i] != s.byte_at(i) {
            return false;
        }
    }
    return true;
}

const fn skip_line(t: []u8, p: &mut usize) {
    while *p < t.len() && t[*p] != b'\n' {
        *p += 1;
    }
    if *p < t.len() {
        *p += 1;
    }
}

const fn scalar(t: []u8, p: &mut usize) Span {
    let n = t.len();
    if t[*p] == b'\'' {
        let s = *p + 1;
        let mut e = s;
        while e < n && t[e] != b'\'' {
            e += 1;
        }
        *p = if e < n {
            e + 1
        } else {
            e
        };
        return Span { at: s as u32, len: (e - s) as u32, kind: 0 };
    }
    let s = *p;
    let mut e = s;
    while e < n && t[e] != b'\n' && t[e] != b',' && t[e] != b']' {
        e += 1;
    }
    *p = e;
    while e > s && t[e - 1] == b' ' {
        e -= 1;
    }
    return Span { at: s as u32, len: (e - s) as u32, kind: 0 };
}

fn flow(t: []u8, p: &mut usize, items: &mut Vector<Span>) bool {
    let n = t.len();
    while *p < n {
        let c = t[*p];
        if c == b']' {
            *p += 1;
            return true;
        }
        if c == b' ' || c == b'\n' || c == b',' {
            *p += 1;
            continue;
        }
        items.push(scalar(t, p));
    }
    return false;
}
