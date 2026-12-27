// LSP support for `build.toml`: diagnostics, section/key completion, and hover.
// Delegates validation directly to `build_system::manifest::parse_check` so editor diagnostics
// match build rules; only the completion/hover description strings live here.
import build_system::manifest as bsys;
import utils::errors as diag;

pub(package) fn diagnostics(src: str) Vector<diag::Diagnostic> {
    let (_, errs) = bsys::parse_check(src, "", false);
    let mut e = errs;
    return replace(&mut e.errors, Vector::<diag::Diagnostic>::new());
}

// Static documentation entry describing one `build.toml` key under section `sec`.
struct Key {
    pub(package) sec: str<'static>,
    pub(package) name: str<'static>,
    pub(package) doc: str<'static>,
}

const KEYS: [Key; 39] = [
    Key { sec: "", name: "bin", doc: "name of the binary this project builds" },
    Key { sec: "", name: "root", doc: "entry source file (default: src/main.spc)" },
    Key { sec: "", name: "out-dir", doc: "directory for build output (default: build)" },
    Key { sec: "", name: "test-dir", doc: "directory scanned for @test files (default: tests)" },
    Key { sec: "", name: "bench-dir", doc: "directory scanned for @bench files (default: bench)" },
    Key { sec: "", name: "ldflags", doc: "extra linker flags, as an array of strings" },
    Key { sec: "", name: "ldlibs", doc: "libraries to link, as an array of strings" },
    Key { sec: "", name: "jobs", doc: "build workers (default: one per core)" },
    Key { sec: "", name: "const-eval-steps", doc: "compile-time evaluation step budget" },
    Key { sec: "", name: "const-eval-memory", doc: "compile-time evaluation memory budget (B, or NK/NM/NG)" },
    Key { sec: "", name: "prove-steps", doc: "proof step budget of one function body outside std (default: 4000000)" },
    Key { sec: "", name: "default-profile", doc: "profile used when none is named" },
    Key { sec: "", name: "std_internals", doc: "name std's unstable pub(package) internals (std::platform)" },
    Key { sec: "", name: "target-features", doc: "CPU features to enable, e.g. [\"relaxed-simd\"] (default: none)" },
    Key {
        sec: "",
        name: "target-cpu",
        doc: "x86_64 level before the feature lists: x86-64, x86-64-v2, x86-64-v2+, x86-64-v3, x86-64-v3+, x86-64-v4, x86-64-v4+",
    },
    Key { sec: "", name: "simd-width", doc: "vector width the planner prefers on AVX-512: 256 (default) or 512" },
    Key {
        sec: "",
        name: "simd-dispatch",
        doc: "x86_64: override the levels run-time copies are made for (default \"x86-64-v2,x86-64-v3,x86-64-v4+\", \"off\" at opt-level 0 or 1), or \"off\"",
    },
    Key {
        sec: "profile.",
        name: "opt-level",
        doc: "0, 1, 2, 3, \"s\" or \"z\": the optimization level of the code and the emitted C",
    },
    Key { sec: "profile.", name: "ldflags", doc: "linker flags for this profile" },
    Key { sec: "profile.", name: "link-args", doc: "linker arguments, each passed as -Wl,<entry>" },
    Key { sec: "profile.", name: "strip", doc: "strip the linked binary (bool)" },
    Key { sec: "profile.", name: "debug", doc: "emit debug information (bool)" },
    Key { sec: "profile.", name: "lockdep", doc: "check the lock order of every mutex at run time (bool)" },
    Key { sec: "profile.", name: "overflow-checks", doc: "trap integer overflow (bool; default: true)" },
    Key { sec: "profile.", name: "target-features", doc: "CPU features for this profile; replaces the build's list" },
    Key { sec: "command.", name: "run", doc: "the command line to run, as an array of strings" },
    Key { sec: "command.", name: "needs-build", doc: "build the project first (bool)" },
    Key { sec: "command.", name: "env", doc: "environment for the command, as an inline table" },
    Key { sec: "lib", name: "name", doc: "library name (default: the project directory)" },
    Key { sec: "lib", name: "root", doc: "library entry source file (default: src/lib.spc)" },
    Key { sec: "lib", name: "type", doc: "array of \"static\" and/or \"shared\"" },
    Key { sec: "bin.", name: "root", doc: "entry source file for this binary target" },
    Key { sec: "doc", name: "name", doc: "site title for super-c doc (default: bin/lib or directory name)" },
    Key { sec: "doc", name: "out-dir", doc: "output directory for super-c doc (default: build/doc)" },
    Key {
        sec: "doc",
        name: "include",
        doc: "extra source/guide directories or .spc/.md files to include, e.g. [\"std\", \"README.md\"]",
    },
    Key { sec: "doc", name: "std", doc: "include standard library modules in super-c doc (bool)" },
    Key { sec: "doc", name: "private", doc: "include private items and fields in super-c doc (bool)" },
    Key { sec: "doc", name: "markdown", doc: "also emit Markdown pages alongside HTML (bool)" },
    Key { sec: "doc", name: "llms-txt", doc: "emit llms.txt index (bool; default: true)" },
];

const SECTIONS: [Key; 5] = [
    Key { sec: "", name: "lib", doc: "build this project as a library" },
    Key { sec: "", name: "profile.", doc: "flags for one build profile, e.g. [profile.release]" },
    Key { sec: "", name: "command.", doc: "a custom subcommand, e.g. [command.fuzz]" },
    Key { sec: "", name: "bin.", doc: "an extra binary target, e.g. [bin.tool]" },
    Key { sec: "", name: "doc", doc: "defaults for super-c doc (name, out-dir, include, std, llms-txt)" },
];

const fn sec_matches(pat: str, sec: str) bool {
    if pat.len() != 0 && pat[pat.len() - 1] == b'.' {
        return sec.len() > pat.len() && sec.starts_with(pat);
    }
    return pat == sec;
}

pub(package) fn section_at(src: str, at: usize) String {
    let mut sec = String::new();
    let mut i: usize = 0;
    let mut line_start: usize = 0;
    while i < src.len() && i < at {
        if src[i] == b'\n' {
            line_start = i + 1;
            i = i + 1;
            continue;
        }
        if i == line_start && src[i] == b'[' {
            let mut j = i + 1;
            while j < src.len() && src[j] != b']' && src[j] != b'\n' {
                j = j + 1;
            }
            if j < src.len() && src[j] == b']' && j <= at {
                sec.clear();
                sec.push_str(src.slice(i + 1, j));
            }
        }
        i = i + 1;
    }
    return sec;
}

const fn word_at(src: str, at: usize) str {
    let mut s = at;
    while s > 0 && is_word(src[s - 1]) {
        s = s - 1;
    }
    let mut e = at;
    while e < src.len() && is_word(src[e]) {
        e = e + 1;
    }
    return src.slice(s, e);
}

const fn is_word(c: u8) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c >= b'0' && c <= b'9' || c == b'-' || c == b'_' || c == b'.';
}

pub(package) const fn in_header(src: str, at: usize) bool {
    let mut i = at;
    while i > 0 && src[i - 1] != b'\n' {
        i = i - 1;
    }
    while i < at {
        if src[i] == b'[' {
            return true;
        }
        if src[i] != b' ' && src[i] != b'\t' {
            return false;
        }
        i = i + 1;
    }
    return false;
}

/// Completion suggestion (`label` and hover `doc`) returned for a `build.toml` cursor position.
pub(package) struct Item {
    pub(package) label: String,
    pub(package) doc: String,
}

pub(package) fn completions(src: str, at: usize) Vector<Item> {
    let mut out = Vector::<Item>::new();
    if in_header(src, at) {
        let secs: []Key = SECTIONS;
        for i in 0..secs.len() {
            let s = secs.at(i);
            out.push(Item { label: String::from_str(s.name), doc: String::from_str(s.doc) });
        }
        return out;
    }
    let sec = section_at(src, at);
    let ks: []Key = KEYS;
    for i in 0..ks.len() {
        let k = ks.at(i);
        if sec_matches(k.sec, &sec) {
            out.push(Item { label: String::from_str(k.name), doc: String::from_str(k.doc) });
        }
    }
    return out;
}

pub(package) fn hover(src: str, at: usize) String {
    let w = word_at(src, at);
    if w.len() == 0 {
        return String::new();
    }
    if in_header(src, at) {
        let secs: []Key = SECTIONS;
        for i in 0..secs.len() {
            let s = secs.at(i);
            let bare = trim_dot(s.name);
            if w == bare || w.starts_with(bare) && s.name[s.name.len() - 1] == b'.' {
                return String::from_str(s.doc);
            }
        }
        return String::new();
    }
    let sec = section_at(src, at);
    let mut doc = String::new();
    let ks: []Key = KEYS;
    for i in 0..ks.len() {
        let k = ks.at(i);
        if k.name == w && sec_matches(k.sec, &sec) {
            doc.clear();
            doc.push_str(k.doc);
        }
    }
    return doc;
}

const fn trim_dot(s: str) str {
    if s.len() != 0 && s[s.len() - 1] == b'.' {
        return s.slice(0, s.len() - 1);
    }
    return s;
}
