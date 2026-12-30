// WASI libc string/memory kernels, character classification, number/scanf scanners, and sort/search.

pub(package) const EINVAL: i32 = 28;
pub(package) const EOVERFLOW: i32 = 61;
pub(package) const ERANGE: i32 = 68;

pub(package) const fn copy(d: *mut u8, s: *const u8, n: usize) {
    let mut i: usize = 0;
    if ((d as usize ^ s as usize) & 7) == 0 {
        while i < n && (d as usize + i & 7) != 0 {
            unsafe d[i] = unsafe s[i];
            i += 1;
        }
        while i + 32 <= n {
            let dw = (unsafe (d + i)) as *mut u64;
            let sw = (unsafe (s + i)) as *const u64;
            unsafe dw[0] = unsafe sw[0];
            unsafe dw[1] = unsafe sw[1];
            unsafe dw[2] = unsafe sw[2];
            unsafe dw[3] = unsafe sw[3];
            i += 32;
        }
        while i + 8 <= n {
            unsafe *((d + i) as *mut u64) = unsafe *((s + i) as *const u64);
            i += 8;
        }
    } else if ((d as usize ^ s as usize) & 3) == 0 {
        while i < n && (d as usize + i & 3) != 0 {
            unsafe d[i] = unsafe s[i];
            i += 1;
        }
        while i + 4 <= n {
            unsafe *((d + i) as *mut u32) = unsafe *((s + i) as *const u32);
            i += 4;
        }
    }
    while i < n {
        unsafe d[i] = unsafe s[i];
        i += 1;
    }
}

const fn copy_back(d: *mut u8, s: *const u8, n: usize) {
    let mut i = n;
    if ((d as usize ^ s as usize) & 7) == 0 {
        while i > 0 && (d as usize + i & 7) != 0 {
            i -= 1;
            unsafe d[i] = unsafe s[i];
        }
        while i >= 8 {
            i -= 8;
            unsafe *((d + i) as *mut u64) = unsafe *((s + i) as *const u64);
        }
    }
    while i > 0 {
        i -= 1;
        unsafe d[i] = unsafe s[i];
    }
}

pub(package) const fn fill(d: *mut u8, c: u8, n: usize) {
    let mut i: usize = 0;
    while i < n && (d as usize + i & 7) != 0 {
        unsafe d[i] = c;
        i += 1;
    }
    let w = c as u64 * 0x0101010101010101u64;
    while i + 8 <= n {
        unsafe *((d + i) as *mut u64) = w;
        i += 8;
    }
    while i < n {
        unsafe d[i] = c;
        i += 1;
    }
}

/// Copies `n` bytes from non-overlapping `src` to `dst` and returns `dst`.
pub(package) const fn memcpy_impl(dst: *mut void, src: *const void, n: usize) *mut void {
    copy(dst as *mut u8, src as *const u8, n);
    return dst;
}

/// Copies `n` bytes from potentially overlapping `src` to `dst` and returns `dst`.
pub(package) const fn memmove_impl(dst: *mut void, src: *const void, n: usize) *mut void {
    let d = dst as usize;
    let s = src as usize;
    if d.wrapping_sub(s) >= n {
        copy(dst as *mut u8, src as *const u8, n);
    } else {
        copy_back(dst as *mut u8, src as *const u8, n);
    }
    return dst;
}

/// Fills `n` bytes at `dst` with byte `c` and returns `dst`.
pub(package) const fn memset_impl(dst: *mut void, c: i32, n: usize) *mut void {
    fill(dst as *mut u8, c as u8, n);
    return dst;
}

/// Compares `n` bytes of `a` and `b` lexicographically as unsigned bytes.
pub(package) const fn memcmp_impl(a: *const void, b: *const void, n: usize) i32 {
    let x = a as *const u8;
    let y = b as *const u8;
    for i in 0..n {
        let d = (unsafe x[i]) as i32 - (unsafe y[i]) as i32;
        if d != 0 {
            return d;
        }
    }
    return 0;
}

/// Finds the first occurrence of byte `c` in `p[0..n]`, or `null` if absent.
pub(package) const fn memchr_impl(p: *const void, c: i32, n: usize) *mut void {
    let s = p as *const u8;
    let b = c as u8;
    for i in 0..n {
        if unsafe s[i] == b {
            return cast_mut(unsafe (s + i));
        }
    }
    return null;
}

/// Returns the length in bytes of NUL-terminated string `s`.
pub(package) const fn strlen_impl(s: *const char) usize {
    let p = s as *const u8;
    let mut i: usize = 0;
    while unsafe p[i] != 0 {
        i += 1;
    }
    return i;
}

/// Returns the length of NUL-terminated string `s`, bounded by `max` bytes.
pub(package) const fn strnlen_impl(s: *const char, max: usize) usize {
    let p = s as *const u8;
    let mut i: usize = 0;
    while i < max && unsafe p[i] != 0 {
        i += 1;
    }
    return i;
}

/// Compares NUL-terminated strings `a` and `b` lexicographically as unsigned bytes.
pub(package) const fn strcmp_impl(a: *const char, b: *const char) i32 {
    let x = a as *const u8;
    let y = b as *const u8;
    let mut i: usize = 0;
    while unsafe x[i] != 0 && unsafe x[i] == unsafe y[i] {
        i += 1;
    }
    return (unsafe x[i]) as i32 - (unsafe y[i]) as i32;
}

/// Compares at most `n` bytes of strings `a` and `b` lexicographically.
pub(package) const fn strncmp_impl(a: *const char, b: *const char, n: usize) i32 {
    let x = a as *const u8;
    let y = b as *const u8;
    if n == 0 {
        return 0;
    }
    let mut i: usize = 0;
    while i + 1 < n && unsafe x[i] != 0 && unsafe x[i] == unsafe y[i] {
        i += 1;
    }
    return (unsafe x[i]) as i32 - (unsafe y[i]) as i32;
}

/// Returns a pointer to the first occurrence of byte `c` in `s` (including NUL), or `null`.
pub(package) const fn strchr_impl(s: *const char, c: i32) *mut char {
    let p = s as *const u8;
    let b = c as u8;
    let mut i: usize = 0;
    loop {
        if unsafe p[i] == b {
            return cast_mut((unsafe (p + i)) as *const char);
        }
        if unsafe p[i] == 0 {
            return null;
        }
        i += 1;
    }
}

pub(package) const fn chrnul(s: *const u8, c: u8) *const u8 {
    let mut i: usize = 0;
    while unsafe s[i] != 0 && unsafe s[i] != c {
        i += 1;
    }
    return unsafe (s + i);
}

/// Returns a pointer to the last occurrence of byte `c` in `s` (including NUL), or `null`.
pub(package) const fn strrchr_impl(s: *const char, c: i32) *mut char {
    let p = s as *const u8;
    let b = c as u8;
    let n = strlen_impl(s);
    let mut i = n + 1;
    while i > 0 {
        i -= 1;
        if unsafe p[i] == b {
            return cast_mut((unsafe (p + i)) as *const char);
        }
    }
    return null;
}

/// Finds the first occurrence of NUL-terminated `needle` in `hay`, or `null`.
pub(package) const fn strstr_impl(hay: *const char, needle: *const char) *mut char {
    let h = hay as *const u8;
    let nd = needle as *const u8;
    let nl = strlen_impl(needle);
    if nl == 0 {
        return cast_mut(hay);
    }
    let mut i: usize = 0;
    while unsafe h[i] != 0 {
        if unsafe h[i] == unsafe nd[0] && strncmp_impl(unsafe (hay + i), needle, nl) == 0 {
            return cast_mut((unsafe (h + i)) as *const char);
        }
        i += 1;
    }
    return null;
}

/// Copies NUL-terminated string `src` into `dst` and returns `dst`.
pub(package) const fn strcpy_impl(dst: *mut char, src: *const char) *mut char {
    copy(dst as *mut u8, src as *const u8, strlen_impl(src) + 1);
    return dst;
}

/// Returns non-zero if `c` is an ASCII alphabetic character.
pub(package) const fn isalpha_impl(c: i32) i32 {
    return ((c as u32 | 32).wrapping_sub(97) < 26) as i32;
}

/// Returns non-zero if `c` is an ASCII decimal digit.
pub(package) const fn isdigit_impl(c: i32) i32 {
    return ((c as u32).wrapping_sub(48) < 10) as i32;
}

/// Returns non-zero if `c` is an ASCII alphanumeric character.
pub(package) const fn isalnum_impl(c: i32) i32 {
    return isalpha_impl(c) | isdigit_impl(c);
}

/// Returns non-zero if `c` is an ASCII whitespace character.
pub(package) const fn isspace_impl(c: i32) i32 {
    return (c == 32 || (c as u32).wrapping_sub(9) < 5) as i32;
}

/// Returns non-zero if `c` is an ASCII uppercase letter.
pub(package) const fn isupper_impl(c: i32) i32 {
    return ((c as u32).wrapping_sub(65) < 26) as i32;
}

/// Returns non-zero if `c` is an ASCII lowercase letter.
pub(package) const fn islower_impl(c: i32) i32 {
    return ((c as u32).wrapping_sub(97) < 26) as i32;
}

/// Returns non-zero if `c` is a printable non-space ASCII character.
pub(package) const fn isgraph_impl(c: i32) i32 {
    return ((c as u32).wrapping_sub(33) < 94) as i32;
}

/// Returns non-zero if `c` is a printable ASCII character (including space).
pub(package) const fn isprint_impl(c: i32) i32 {
    return ((c as u32).wrapping_sub(32) < 95) as i32;
}

/// Returns non-zero if `c` is an ASCII punctuation character.
pub(package) const fn ispunct_impl(c: i32) i32 {
    return (isgraph_impl(c) != 0 && isalnum_impl(c) == 0) as i32;
}

/// Returns non-zero if `c` is an ASCII control character.
pub(package) const fn iscntrl_impl(c: i32) i32 {
    return (c as u32 < 32 || c == 127) as i32;
}

/// Returns non-zero if `c` is ASCII space or horizontal tab.
pub(package) const fn isblank_impl(c: i32) i32 {
    return (c == 32 || c == 9) as i32;
}

/// Returns non-zero if `c` is an ASCII hexadecimal digit.
pub(package) const fn isxdigit_impl(c: i32) i32 {
    return (isdigit_impl(c) != 0 || (c as u32 | 32).wrapping_sub(97) < 6) as i32;
}

/// Converts ASCII lowercase letter `c` to uppercase; leaves other values unchanged.
pub(package) const fn toupper_impl(c: i32) i32 {
    if islower_impl(c) != 0 {
        return c & 0x5f;
    }
    return c;
}

/// Converts ASCII uppercase letter `c` to lowercase; leaves other values unchanged.
pub(package) const fn tolower_impl(c: i32) i32 {
    if isupper_impl(c) != 0 {
        return c | 32;
    }
    return c;
}
// `strtol`/`strtod` (`kind == 0`, memory buffer `s`) and `scanf` (`kind != 0`, `Stream`).
pub(package) struct ScanAlloc {
    pub(package) alloc: fn(usize) *mut void,
    pub(package) realloc: fn(*mut void, usize) *mut void,
    pub(package) free: fn(*mut void),
}

const fn scan_noop_get(_st: *mut void) i32 {
    return -1;
}

const fn scan_noop_unget(_st: *mut void) {}

pub(package) struct Scan {
    pub(package) s: *const u8,
    pub(package) pos: usize,
    // Set when parsing encountered a malformed token requiring error return.
    pub(package) bad: bool,
    pub(package) kind: u8,
    // Baseline byte count recorded at the start of a conversion (`scnt` delta origin).
    pub(package) at: usize,
    pub(package) st: *mut void,
    // Remaining bytes allowed by the active `%<width>` field limit (`<= 0` means unlimited).
    pub(package) lim: i64,
    // True once the cursor hit EOF or its field-width boundary.
    pub(package) end: bool,
    pub(package) get_fn: fn(*mut void) i32,
    pub(package) unget_fn: fn(*mut void),
    pub(package) set_err: fn(i32),
    pub(package) utf8: bool,
}

pub(package) const fn scan_of(
    kind: u8,
    s: *const u8,
    st: *mut void,
    get_fn: fn(*mut void) i32,
    unget_fn: fn(*mut void),
    set_err: fn(i32),
    utf8: bool,
) Scan {
    return Scan {
        s: s,
        pos: 0,
        bad: false,
        kind: kind,
        at: 0,
        st: st,
        lim: 0,
        end: false,
        get_fn: get_fn,
        unget_fn: unget_fn,
        set_err: set_err,
        utf8: utf8,
    };
}

extend Scan {
    fn get(self: &mut Scan) i32 {
        if self.kind == 0 {
            let c = (unsafe self.s[self.pos]) as i32;
            self.pos += 1;
            return c;
        }
        if self.end || self.lim != 0 && self.pos as i64 >= self.lim {
            self.end = true;
            return -1;
        }
        let mut c: i32 = 0;
        if self.kind == 1 {
            c = unsafe self.s[self.at];
            if c == 0 {
                self.end = true;
                return -1;
            }
            self.at += 1;
        } else {
            c = self.get_fn(self.st);
            if c < 0 {
                self.end = true;
                return -1;
            }
        }
        self.pos += 1;
        return c;
    }

    fn unget(self: &mut Scan) {
        if self.kind == 0 {
            self.pos -= 1;
            return;
        }
        if self.end {
            return;
        }
        self.pos -= 1;
        if self.kind == 1 {
            self.at -= 1;
        } else {
            self.unget_fn(self.st);
        }
    }

    const fn limit(self: &mut Scan, n: i64) {
        self.lim = n;
        self.pos = 0;
        self.end = false;
        self.bad = false;
    }

    pub(package) const fn used(self: &Scan) usize {
        return if self.bad {
            0usize
        } else {
            self.pos
        };
    }
}

const fn digit_val(c: i32) u32 {
    let u = c as u32;
    if u.wrapping_sub(48) < 10 {
        return u - 48;
    }
    if (u | 32).wrapping_sub(97) < 26 {
        return (u | 32) - 87;
    }
    return 255;
}

fn intscan(f: &mut Scan, base0: u32, lim: u64, pok: bool) u64 {
    let mut base = base0;
    if base > 36 || base == 1 {
        f.set_err(EINVAL);
        return 0;
    }
    let mut c = f.get();
    while isspace_impl(c) != 0 {
        c = f.get();
    }
    let mut neg: u64 = 0;
    if c == 43 || c == 45 {
        if c == 45 {
            neg = ~0u64;
        }
        c = f.get();
    }
    if (base == 0 || base == 16) && c == 48 {
        c = f.get();
        if (c | 32) == 120 {
            c = f.get();
            if digit_val(c) >= 16 {
                f.unget();
                if pok {
                    f.unget();
                } else {
                    f.bad = true;
                }
                return 0;
            }
            base = 16;
        } else if base == 0 {
            base = 8;
        }
    } else {
        if base == 0 {
            base = 10;
        }
        if digit_val(c) >= base {
            f.unget();
            f.bad = true;
            f.set_err(EINVAL);
            return 0;
        }
    }
    let mut y: u64 = 0;
    let mut over = false;
    while digit_val(c) < base {
        let d = digit_val(c) as u64;
        if !over {
            if y > (~0u64 - d) / base as u64 {
                over = true;
            } else {
                y = y * base as u64 + d;
            }
        }
        c = f.get();
    }
    f.unget();
    if over {
        f.set_err(ERANGE);
        y = lim;
        if (lim & 1) != 0 {
            neg = 0;
        }
    }
    if y >= lim {
        if (lim & 1) == 0 && neg == 0 {
            f.set_err(ERANGE);
            return lim - 1;
        } else if y > lim {
            f.set_err(ERANGE);
            return lim;
        }
    }
    return (y ^ neg).wrapping_sub(neg);
}

pub(package) fn strtox(s: *const char, end: *mut *mut char, base: i32, lim: u64, set_err: fn(i32)) u64 {
    let mut f = scan_of(0, s as *const u8, null, scan_noop_get, scan_noop_unget, set_err, false);
    let y = intscan(&mut f, base as u32, lim, true);
    if end != null {
        unsafe *end = cast_mut(unsafe (s + f.used()));
    }
    return y;
}

/// Parses signed `isize` integer from `s` in `base`, storing the stop pointer in `*end`.
pub(package) const fn ato(s: *const char) i64 {
    let p = s as *const u8;
    let mut i: usize = 0;
    while isspace_impl(unsafe p[i]) != 0 {
        i += 1;
    }
    let mut neg = false;
    if unsafe p[i] == 45 {
        neg = true;
        i += 1;
    } else if unsafe p[i] == 43 {
        i += 1;
    }
    let mut n: i64 = 0;
    while isdigit_impl(unsafe p[i]) != 0 {
        n = n.wrapping_mul(10).wrapping_sub(unsafe p[i] - 48);
        i += 1;
    }
    return if neg {
        n
    } else {
        n.wrapping_neg()
    };
}

pub(package) const INT_MAX: i32 = 2147483647;
pub(package) const INT_MIN: i32 = -INT_MAX - 1;
pub(package) union Bits64 {
    pub(package) f: f64,
    pub(package) u: u64,
}

// Type-punning union converting between `*const T`, integer addresses, and `*mut T`.
pub(package) union MutPtr<T> {
    pub(package) c: *const T,
    pub(package) a: usize,
    pub(package) m: *mut T,
}

pub(package) const fn cast_mut<T>(p: *const T) *mut T {
    let u = MutPtr::<T> { c: p };
    return u.m;
}

pub(package) const fn addr_mut<T>(a: usize) *mut T {
    let u = MutPtr::<T> { a: a };
    return u.m;
}

const SIZE_HH: i32 = -2;
const SIZE_H: i32 = -1;
const SIZE_DEF: i32 = 0;
const SIZE_L: i32 = 1;
const SIZE_LD: i32 = 2;
const SIZE_LL: i32 = 3;

const BITTAB: [u32; 51] = [
    0xc0000002,
    0xc0000003,
    0xc0000004,
    0xc0000005,
    0xc0000006,
    0xc0000007,
    0xc0000008,
    0xc0000009,
    0xc000000a,
    0xc000000b,
    0xc000000c,
    0xc000000d,
    0xc000000e,
    0xc000000f,
    0xc0000010,
    0xc0000011,
    0xc0000012,
    0xc0000013,
    0xc0000014,
    0xc0000015,
    0xc0000016,
    0xc0000017,
    0xc0000018,
    0xc0000019,
    0xc000001a,
    0xc000001b,
    0xc000001c,
    0xc000001d,
    0xc000001e,
    0xc000001f,
    0xb3000000,
    0xc3000001,
    0xc3000002,
    0xc3000003,
    0xc3000004,
    0xc3000005,
    0xc3000006,
    0xc3000007,
    0xc3000008,
    0xc3000009,
    0xc300000a,
    0xc300000b,
    0xc300000c,
    0xd300000d,
    0xc300000e,
    0xc300000f,
    0xbb0c0000,
    0xc30c0001,
    0xc30c0002,
    0xc30c0003,
    0xdb0c0004,
];

fn mb_byte(st: &mut u32, b: u8, wc: &mut i32, utf8: bool, set_err: fn(i32)) i32 {
    let c = *st;
    if c == 0 {
        if b < 0x80 {
            *wc = b;
            return (b != 0) as i32;
        }
        if !utf8 {
            *wc = 0xdfff & (b as i8) as i32;
            return 1;
        }
        if (b as u32).wrapping_sub(0xc2) > 0xf4 - 0xc2 {
            set_err(25);
            return -1;
        }
        *st = BITTAB[(b - 0xc2) as usize];
        return -2;
    }
    let b3 = (b >> 3) as i32;
    if ((b3 - 0x10 | b3 + (c as i32 >> 26)) & ~7) != 0 {
        *st = 0;
        set_err(25);
        return -1;
    }
    let n = c << 6 | (b - 0x80) as u32;
    if (n & 1u32 << 31) == 0 {
        *st = 0;
        *wc = n as i32;
        return 1;
    }
    *st = n;
    return -2;
}

const fn store_int(dest: *mut void, size: i32, i: u64) {
    if dest == null {
        return;
    }
    if size == SIZE_HH {
        unsafe *(dest as *mut u8) = i as u8;
    } else if size == SIZE_H {
        unsafe *(dest as *mut u16) = i as u16;
    } else if size == SIZE_DEF {
        unsafe *(dest as *mut u32) = i as u32;
    } else if size == SIZE_L {
        unsafe *(dest as *mut usize) = i as usize;
    } else if size == SIZE_LL {
        unsafe *(dest as *mut u64) = i;
    }
}

fn arg_n(ap: va_list, n: u32) *mut void {
    let ap2 = ap;
    for _ in 1..n {
        let _ = unsafe va_arg(ap2, *mut void);
    }
    return unsafe va_arg(ap2, *mut void);
}

const fn scnt(f: &Scan) u64 {
    return f.used() as u64;
}

// Core musl-derived `scanf`/`sscanf` engine reading from `f` according to `fmt`.
// Supports `%*` suppression, `%n$` positional destinations, `%m` allocation, scansets `%[...]`,
// wide `%ls`/`%lc`, integers, and floats. Returns assigned item count or `EOF` (`-1`) on early input failure.
pub(package) fn vscan(f: &mut Scan, fmt: *const char, ap0: va_list, sa: ScanAlloc) i32 {
    let ap = ap0;
    let mut matches: i32 = 0;
    let mut pos: u64 = 0;
    let mut scanset = [0u8; 257];
    let mut alloc = false;
    let mut s: *mut u8 = null;
    let mut wcs: *mut i32 = null;
    let mut failed: i32 = 0;
    let mut p = fmt as *const u8;
    while unsafe p[0] != 0 {
        alloc = false;
        let pc = unsafe p[0];
        // Match whitespace directives and literal characters (including `%%`).
        if isspace_impl(pc) != 0 {
            while isspace_impl(unsafe p[1]) != 0 {
                p = unsafe (p + 1);
            }
            f.limit(0);
            while isspace_impl(f.get()) != 0 {}
            f.unget();
            pos += scnt(f);
            p = unsafe (p + 1);
            continue;
        }
        if pc != 37 || unsafe p[1] == 37 {
            f.limit(0);
            let mut c: i32 = 0;
            if pc == 37 {
                p = unsafe (p + 1);
                c = f.get();
                while isspace_impl(c) != 0 {
                    c = f.get();
                }
            } else {
                c = f.get();
            }
            if c != (unsafe p[0]) as i32 {
                f.unget();
                failed = if c < 0 {
                    1
                } else {
                    2
                };
                break;
            }
            pos += scnt(f);
            p = unsafe (p + 1);
            continue;
        }
        // Parse conversion header: suppression/positional arg, field width, `%m`, length modifier, and specifier.
        p = unsafe (p + 1);
        let mut dest: *mut void = null;
        if unsafe p[0] == 42 {
            p = unsafe (p + 1);
        } else if isdigit_impl(unsafe p[0]) != 0 && unsafe p[1] == 36 {
            dest = arg_n(ap, unsafe p[0] - 48);
            p = unsafe (p + 2);
        } else {
            dest = unsafe va_arg(ap, *mut void);
        }
        let mut width: i32 = 0;
        while isdigit_impl(unsafe p[0]) != 0 {
            width = width.wrapping_mul(10).wrapping_add(unsafe p[0] - 48);
            p = unsafe (p + 1);
        }
        if unsafe p[0] == 109 {
            wcs = null;
            s = null;
            alloc = dest != null;
            p = unsafe (p + 1);
        }
        let mut size = SIZE_DEF;
        let c0 = unsafe p[0];
        p = unsafe (p + 1);
        if c0 == 104 {
            if unsafe p[0] == 104 {
                p = unsafe (p + 1);
                size = SIZE_HH;
            } else {
                size = SIZE_H;
            }
        } else if c0 == 108 {
            if unsafe p[0] == 108 {
                p = unsafe (p + 1);
                size = SIZE_LL;
            } else {
                size = SIZE_L;
            }
        } else if c0 == 106 {
            size = SIZE_LL;
        } else if c0 == 122 || c0 == 116 {
            size = SIZE_L;
        } else if c0 == 76 {
            size = SIZE_LD;
        } else if c0 != 0 && unsafe *chrnul("diouxaefgAEFGXsc[SCpn".ptr(), c0) != 0 {
            p = unsafe (p - 1);
        } else {
            failed = 1;
            break;
        }
        let mut t = (unsafe p[0]) as i32;
        if t == 0 {
            failed = 1;
            break;
        }
        if (t & 0x2f) == 3 {
            t |= 32;
            size = SIZE_L;
        }
        if t == 99 {
            if width < 1 {
                width = 1;
            }
        } else if t == 110 {
            store_int(dest, size, pos);
            p = unsafe (p + 1);
            continue;
        } else if t != 91 {
            f.limit(0);
            while isspace_impl(f.get()) != 0 {}
            f.unget();
            pos += scnt(f);
        }
        f.limit(width);
        if f.get() < 0 {
            failed = 1;
            break;
        }
        f.unget();
        // Execute conversion: string/char/scanset (`%s/%c/%[...]`), floating-point, or integer.
        if t == 115 || t == 99 || t == 91 {
            if t == 99 || t == 115 {
                for i in 0..257usize {
                    scanset[i] = 255;
                }
                scanset[0] = 0;
                if t == 115 {
                    for w in [9u8, 10, 11, 12, 13, 32] {
                        scanset[1 + w as usize] = 0;
                    }
                }
            } else {
                p = unsafe (p + 1);
                let mut invert: u8 = 0;
                if unsafe p[0] == 94 {
                    p = unsafe (p + 1);
                    invert = 1;
                }
                for i in 0..257usize {
                    scanset[i] = invert;
                }
                scanset[0] = 0;
                if unsafe p[0] == 45 {
                    p = unsafe (p + 1);
                    scanset[1 + 45] = 1 - invert;
                } else if unsafe p[0] == 93 {
                    p = unsafe (p + 1);
                    scanset[1 + 93] = 1 - invert;
                }
                while unsafe p[0] != 93 {
                    if unsafe p[0] == 0 {
                        failed = 1;
                        break;
                    }
                    if unsafe p[0] == 45 && unsafe p[1] != 0 && unsafe p[1] != 93 {
                        let mut c = unsafe *(p - 1);
                        p = unsafe (p + 1);
                        while c < unsafe p[0] {
                            scanset[1 + c as usize] = 1 - invert;
                            c += 1;
                        }
                    }
                    scanset[1 + (unsafe p[0]) as usize] = 1 - invert;
                    p = unsafe (p + 1);
                }
                if failed != 0 {
                    break;
                }
            }
            wcs = null;
            s = null;
            let mut i: usize = 0;
            let mut k: usize = if t == 99 {
                width as usize + 1
            } else {
                31usize
            };
            if size == SIZE_L {
                if alloc {
                    wcs = sa.alloc(k * 4) as *mut i32;
                    if wcs == null {
                        failed = 1;
                        break;
                    }
                } else {
                    wcs = dest as *mut i32;
                }
                let mut st: u32 = 0;
                let mut c = f.get();
                while scanset[(c + 1) as usize] != 0 {
                    let mut wc: i32 = 0;
                    let r = mb_byte(&mut st, c as u8, &mut wc, f.utf8, f.set_err);
                    if r == -1 {
                        failed = 1;
                        break;
                    }
                    if r != -2 {
                        if wcs != null {
                            unsafe wcs[i] = wc;
                            i += 1;
                        }
                        if alloc && i == k {
                            k += k + 1;
                            let tmp = sa.realloc(wcs, k * 4) as *mut i32;
                            if tmp == null {
                                failed = 1;
                                break;
                            }
                            wcs = tmp;
                        }
                    }
                    c = f.get();
                }
                if failed != 0 {
                    break;
                }
                if st != 0 {
                    failed = 1;
                    break;
                }
            } else if alloc {
                s = sa.alloc(k) as *mut u8;
                if s == null {
                    failed = 1;
                    break;
                }
                let mut c = f.get();
                while scanset[(c + 1) as usize] != 0 {
                    unsafe s[i] = c as u8;
                    i += 1;
                    if i == k {
                        k += k + 1;
                        let tmp = sa.realloc(s, k) as *mut u8;
                        if tmp == null {
                            failed = 1;
                            break;
                        }
                        s = tmp;
                    }
                    c = f.get();
                }
                if failed != 0 {
                    break;
                }
            } else if dest != null {
                s = dest as *mut u8;
                let mut c = f.get();
                while scanset[(c + 1) as usize] != 0 {
                    unsafe s[i] = c as u8;
                    i += 1;
                    c = f.get();
                }
            } else {
                while scanset[(f.get() + 1) as usize] != 0 {}
            }
            f.unget();
            if scnt(f) == 0 || t == 99 && scnt(f) != width as u64 {
                failed = 2;
                break;
            }
            if alloc {
                if size == SIZE_L {
                    unsafe *(dest as *mut *mut i32) = wcs;
                } else {
                    unsafe *(dest as *mut *mut u8) = s;
                }
            }
            if t != 99 {
                if wcs != null {
                    unsafe wcs[i] = 0;
                }
                if s != null {
                    unsafe s[i] = 0;
                }
            }
        } else if (t | 32) == 97 || (t | 32) == 101 || (t | 32) == 102 || (t | 32) == 103 {
            if size == SIZE_LD {
                failed = 1;
                break;
            }
            if size != SIZE_DEF && size != SIZE_L {
                failed = 2;
                break;
            }
            let y = floatscan(f, size, false);
            if scnt(f) == 0 {
                failed = 2;
                break;
            }
            if dest != null {
                if size == SIZE_DEF {
                    unsafe *(dest as *mut f32) = y as f32;
                } else if size == SIZE_L {
                    unsafe *(dest as *mut f64) = y;
                }
            }
        } else if t < 128 && unsafe *chrnul("pXxoudi".ptr(), t as u8) != 0 {
            let base: u32 = if t == 112 || t == 88 || t == 120 {
                16
            } else if t == 111 {
                8
            } else if t == 100 || t == 117 {
                10
            } else {
                0
            };
            let x = intscan(f, base, ~0u64, false);
            if scnt(f) == 0 {
                failed = 2;
                break;
            }
            if t == 112 && dest != null {
                unsafe *(dest as *mut *mut void) = addr_mut::<void>(x as usize);
            } else {
                store_int(dest, size, x);
            }
        } else {
            failed = 1;
            break;
        }
        pos += scnt(f);
        if dest != null {
            matches += 1;
        }
        p = unsafe (p + 1);
    }
    if failed == 1 && matches == 0 {
        matches -= 1;
    }
    if failed != 0 && alloc {
        sa.free(s);
        sa.free(wcs);
    }
    return matches;
}

extern "C" "math.h" {
    fn scalbn(x: f64, n: i32) f64;
    fn fmod(x: f64, y: f64) f64;
    fn copysign(x: f64, y: f64) f64;
    fn fabs(x: f64) f64;
}

const KMAX: usize = 128;
const KMASK: usize = KMAX - 1;
const LDBL_MANT_DIG: i32 = 53;
const DBL_MAX: f64 = 1.7976931348623157e308;
const DBL_MIN: f64 = 2.2250738585072014e-308;
const INF: f64 = nan_of(0x7ff0000000000000);
const NAN: f64 = nan_of(0x7ff8000000000000);

const fn nan_of(b: u64) f64 {
    let u = Bits64 { u: b };
    return u.f;
}

fn scanexp(f: &mut Scan, pok: bool) i64 {
    let mut neg = false;
    let mut c = f.get();
    if c == 43 || c == 45 {
        neg = c == 45;
        c = f.get();
        if (c as u32).wrapping_sub(48) >= 10 && pok {
            f.unget();
        }
    }
    if (c as u32).wrapping_sub(48) >= 10 {
        f.unget();
        return -9223372036854775807 - 1;
    }
    let mut x: i32 = 0;
    while (c as u32).wrapping_sub(48) < 10 && x < INT_MAX / 10 {
        x = 10 * x + c - 48;
        c = f.get();
    }
    let mut y = x as i64;
    while (c as u32).wrapping_sub(48) < 10 && y < 9223372036854775807 / 100 {
        y = 10 * y + (c - 48) as i64;
        c = f.get();
    }
    while (c as u32).wrapping_sub(48) < 10 {
        c = f.get();
    }
    f.unget();
    return if neg {
        0 - y
    } else {
        y
    };
}

const P10S: [u32; 8] = [10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000];
const TH: [u32; 2] = [9007199, 254740991];

// Parses an exact decimal floating-point literal from `f` using circular base-10^9 limbs
// (`x[a..z]`), scaling by powers of 2 until the leading 53+ bits are aligned for single-rounded
// conversion to `f64` (precision `bits0`, min exponent `emin`). Sets `ERANGE`/`f.bad` on error.
fn decfloat(f: &mut Scan, c0: i32, bits0: i32, emin: i32, sign: i32, pok: bool) f64 {
    let mut x = [0u32; KMAX];
    let mut c = c0;
    let mut bits = bits0;
    let mut j: i32 = 0;
    let mut k: usize = 0;
    let mut lrp: i64 = 0;
    let mut dc: i64 = 0;
    let mut lnz: i64 = 0;
    let mut gotdig = false;
    let mut gotrad = false;
    let mut e2: i32 = 0;
    let emax = 0 - emin - bits + 3;
    let mut denormal = false;
    let mut frac: f64 = 0.0;
    let mut bias: f64 = 0.0;
    let sg = sign as f64;
    // Scan significand digits into 9-digit limbs (folding excess digits into sticky bit) and `e`/`E` exponent.
    while c == 48 {
        gotdig = true;
        c = f.get();
    }
    if c == 46 {
        gotrad = true;
        c = f.get();
        while c == 48 {
            gotdig = true;
            lrp -= 1;
            c = f.get();
        }
    }
    x[0] = 0;
    while (c as u32).wrapping_sub(48) < 10 || c == 46 {
        if c == 46 {
            if gotrad {
                break;
            }
            gotrad = true;
            lrp = dc;
        } else if k < KMAX - 3 {
            dc += 1;
            if c != 48 {
                lnz = dc;
            }
            if j != 0 {
                x[k] = x[k] * 10 + (c - 48) as u32;
            } else {
                x[k] = (c - 48) as u32;
            }
            j += 1;
            if j == 9 {
                k += 1;
                j = 0;
            }
            gotdig = true;
        } else {
            dc += 1;
            if c != 48 {
                lnz = ((KMAX - 4) * 9) as i64;
                x[KMAX - 4] |= 1;
            }
        }
        c = f.get();
    }
    if !gotrad {
        lrp = dc;
    }
    if gotdig && (c | 32) == 101 {
        let mut e10 = scanexp(f, pok);
        if e10 == -9223372036854775807 - 1 {
            if pok {
                f.unget();
            } else {
                f.bad = true;
                return 0.0;
            }
            e10 = 0;
        }
        lrp += e10;
    } else if c >= 0 {
        f.unget();
    }
    if !gotdig {
        f.set_err(EINVAL);
        f.bad = true;
        return 0.0;
    }
    // Fast paths for exact small integers/decimals, overflow, and underflow before big-int scaling.
    if x[0] == 0 {
        return sg * 0.0;
    }
    if lrp == dc && dc < 10 && (bits > 30 || x[0] >> bits as u32 == 0) {
        return sg * x[0] as f64;
    }
    if lrp > (0 - emin / 2) as i64 {
        f.set_err(ERANGE);
        return sg * DBL_MAX * DBL_MAX;
    }
    if lrp < (emin - 2 * LDBL_MANT_DIG) as i64 {
        f.set_err(ERANGE);
        return sg * DBL_MIN * DBL_MIN;
    }
    if j != 0 {
        while j < 9 {
            x[k] *= 10;
            j += 1;
        }
        k += 1;
        j = 0;
    }
    let mut a: usize = 0;
    let mut z = k;
    let mut rp = lrp as i32;
    if lnz < 9 && lnz <= rp as i64 && rp < 18 {
        if rp == 9 {
            return sg * x[0] as f64;
        }
        if rp < 9 {
            return sg * x[0] as f64 / P10S[(8 - rp) as usize] as f64;
        }
        let bitlim = bits - 3 * (rp - 9);
        if bitlim > 30 || x[0] >> bitlim as u32 == 0 {
            return sg * x[0] as f64 * P10S[(rp - 10) as usize] as f64;
        }
    }
    while x[z - 1] == 0 {
        z -= 1;
    }
    // Align radix point `rp` to a multiple of 9, then shift by powers of 2 until `x[a..z]` fits `[TH, 10^18)`.
    if rp % 9 != 0 {
        let rpm9 = if rp >= 0 {
            rp % 9
        } else {
            rp % 9 + 9
        };
        let p10 = P10S[(8 - rpm9) as usize];
        let mut carry: u32 = 0;
        k = a;
        while k != z {
            let tmp = x[k] % p10;
            x[k] = x[k] / p10 + carry;
            carry = 1000000000 / p10 * tmp;
            if k == a && x[k] == 0 {
                a = a + 1 & KMASK;
                rp -= 9;
            }
            k += 1;
        }
        if carry != 0 {
            x[z] = carry;
            z += 1;
        }
        rp += 9 - rpm9;
    }
    while rp < 18 || rp == 18 && x[a] < TH[0] {
        let mut carry: u32 = 0;
        e2 -= 29;
        k = z + KMASK & KMASK;
        loop {
            let tmp = (x[k] as u64 << 29) + carry as u64;
            if tmp > 1000000000 {
                carry = (tmp / 1000000000) as u32;
                x[k] = (tmp % 1000000000) as u32;
            } else {
                carry = 0;
                x[k] = tmp as u32;
            }
            if k == (z + KMASK & KMASK) && k != a && x[k] == 0 {
                z = k;
            }
            if k == a {
                break;
            }
            k = k + KMASK & KMASK;
        }
        if carry != 0 {
            rp += 9;
            a = a + KMASK & KMASK;
            if a == z {
                z = z + KMASK & KMASK;
                x[z + KMASK & KMASK] |= x[z];
            }
            x[a] = carry;
        }
    }
    let mut i: usize = 0;
    loop {
        let mut carry: u32 = 0;
        let mut sh: u32 = 1;
        i = 0;
        while i < 2 {
            k = a + i & KMASK;
            if k == z || x[k] < TH[i] {
                i = 2;
                break;
            }
            if x[a + i & KMASK] > TH[i] {
                break;
            }
            i += 1;
        }
        if i == 2 && rp == 18 {
            break;
        }
        if rp > 27 {
            sh = 9;
        }
        e2 += sh as i32;
        k = a;
        while k != z {
            let tmp = x[k] & (1u32 << sh) - 1;
            x[k] = (x[k] >> sh) + carry;
            carry = (1000000000u32 >> sh) * tmp;
            if k == a && x[k] == 0 {
                a = a + 1 & KMASK;
                i = i.wrapping_sub(1);
                rp -= 9;
            }
            k = k + 1 & KMASK;
        }
        if carry != 0 {
            if (z + 1 & KMASK) != a {
                x[z] = carry;
                z = z + 1 & KMASK;
            } else {
                x[z + KMASK & KMASK] |= 1;
            }
        }
    }
    // Assemble top two limbs into `f64`, fold remaining limbs into half-way sticky rounding, and `scalbn`.
    let mut y: f64 = 0.0;
    i = 0;
    while i < 2 {
        if (a + i & KMASK) == z {
            z = z + 1 & KMASK;
            x[z + KMASK & KMASK] = 0;
        }
        y = 1000000000.0 * y + x[a + i & KMASK] as f64;
        i += 1;
    }
    y *= sg;
    if bits > LDBL_MANT_DIG + e2 - emin {
        bits = LDBL_MANT_DIG + e2 - emin;
        if bits < 0 {
            bits = 0;
        }
        denormal = true;
    }
    if bits < LDBL_MANT_DIG {
        bias = unsafe copysign(scalbn(1.0, 2 * LDBL_MANT_DIG - bits - 1), y);
        frac = unsafe fmod(y, scalbn(1.0, LDBL_MANT_DIG - bits));
        y -= frac;
        y += bias;
    }
    if (a + i & KMASK) != z {
        let t = x[a + i & KMASK];
        if t < 500000000 && (t != 0 || (a + i + 1 & KMASK) != z) {
            frac += 0.25 * sg;
        } else if t > 500000000 {
            frac += 0.75 * sg;
        } else if t == 500000000 {
            if (a + i + 1 & KMASK) == z {
                frac += 0.5 * sg;
            } else {
                frac += 0.75 * sg;
            }
        }
        if LDBL_MANT_DIG - bits >= 2 && unsafe fmod(frac, 1.0) == 0.0 {
            frac += 1.0;
        }
    }
    y += frac;
    y -= bias;
    if (e2 + LDBL_MANT_DIG & INT_MAX) > emax - 5 {
        if unsafe fabs(y) >= 2.0 / 2.220446049250313e-16 {
            if denormal && bits == LDBL_MANT_DIG + e2 - emin {
                denormal = false;
            }
            y *= 0.5;
            e2 += 1;
        }
        if e2 + LDBL_MANT_DIG > emax || denormal && frac != 0.0 {
            f.set_err(ERANGE);
        }
    }
    return unsafe scalbn(y, e2);
}

// Parses a hexadecimal floating-point literal (`0x...p±exp`, prefix already consumed) from `f`
// with exact single rounding for `bits0` significand bits and minimum exponent `emin`.
fn hexfloat(f: &mut Scan, bits0: i32, emin: i32, sign: i32, pok: bool) f64 {
    let mut bits = bits0;
    let mut x: u32 = 0;
    let mut y: f64 = 0.0;
    let mut scale: f64 = 1.0;
    let mut bias: f64 = 0.0;
    let mut gottail = false;
    let mut gotrad = false;
    let mut gotdig = false;
    let mut rp: i64 = 0;
    let mut dc: i64 = 0;
    let mut e2: i64 = 0;
    let sg = sign as f64;
    // Collect hex digits into 32-bit `x`, fractional tail `y`, and sticky bit `gottail`.
    let mut c = f.get();
    while c == 48 {
        gotdig = true;
        c = f.get();
    }
    if c == 46 {
        gotrad = true;
        c = f.get();
        rp = 0;
        while c == 48 {
            gotdig = true;
            rp -= 1;
            c = f.get();
        }
    }
    while (c as u32).wrapping_sub(48) < 10 || (c as u32 | 32).wrapping_sub(97) < 6 || c == 46 {
        if c == 46 {
            if gotrad {
                break;
            }
            rp = dc;
            gotrad = true;
        } else {
            gotdig = true;
            let d = if c > 57 {
                (c | 32) + 10 - 97
            } else {
                c - 48
            };
            if dc < 8 {
                x = x * 16 + d as u32;
            } else if dc < (LDBL_MANT_DIG / 4 + 1) as i64 {
                scale /= 16.0;
                y += d as f64 * scale;
            } else if d != 0 && !gottail {
                y += 0.5 * scale;
                gottail = true;
            }
            dc += 1;
        }
        c = f.get();
    }
    if !gotdig {
        f.unget();
        if pok {
            f.unget();
            if gotrad {
                f.unget();
            }
        } else {
            f.bad = true;
        }
        return sg * 0.0;
    }
    if !gotrad {
        rp = dc;
    }
    while dc < 8 {
        x *= 16;
        dc += 1;
    }
    if (c | 32) == 112 {
        e2 = scanexp(f, pok);
        if e2 == -9223372036854775807 - 1 {
            if pok {
                f.unget();
            } else {
                f.bad = true;
                return 0.0;
            }
            e2 = 0;
        }
    } else {
        f.unget();
    }
    e2 += 4 * rp - 32;
    if x == 0 {
        return sg * 0.0;
    }
    if e2 > (0 - emin) as i64 {
        f.set_err(ERANGE);
        return sg * DBL_MAX * DBL_MAX;
    }
    if e2 < (emin - 2 * LDBL_MANT_DIG) as i64 {
        f.set_err(ERANGE);
        return sg * DBL_MIN * DBL_MIN;
    }
    // Normalize `x` so bit 31 is set, apply subnormal/target precision bias rounding, and `scalbn`.
    while x < 0x80000000 {
        if y >= 0.5 {
            x += x + 1;
            y += y - 1.0;
        } else {
            x += x;
            y += y;
        }
        e2 -= 1;
    }
    if bits as i64 > 32 + e2 - emin as i64 {
        bits = (32 + e2 - emin as i64) as i32;
        if bits < 0 {
            bits = 0;
        }
    }
    if bits < LDBL_MANT_DIG {
        bias = unsafe copysign(scalbn(1.0, 32 + LDBL_MANT_DIG - bits - 1), sg);
    }
    if bits < 32 && y != 0.0 && (x & 1) == 0 {
        x += 1;
        y = 0.0;
    }
    y = bias + sg * x as f64 + sg * y;
    y -= bias;
    if y == 0.0 {
        f.set_err(ERANGE);
    }
    return unsafe scalbn(y, e2 as i32);
}

pub(package) fn floatscan(f: &mut Scan, prec: i32, pok: bool) f64 {
    let bits = if prec == 0 {
        24
    } else {
        53
    };
    let emin = if prec == 0 {
        -125 - bits
    } else {
        -1021 - bits
    };
    let mut sign: i32 = 1;
    let mut c = f.get();
    while isspace_impl(c) != 0 {
        c = f.get();
    }
    if c == 43 || c == 45 {
        if c == 45 {
            sign = -1;
        }
        c = f.get();
    }
    let inf = "infinity".ptr();
    let mut i: usize = 0;
    while i < 8 && (c | 32) == (unsafe inf[i]) as i32 {
        if i < 7 {
            c = f.get();
        }
        i += 1;
    }
    if i == 3 || i == 8 || i > 3 && pok {
        if i != 8 {
            f.unget();
            if pok {
                while i > 3 {
                    f.unget();
                    i -= 1;
                }
            }
        }
        return sign as f64 * INF;
    }
    if i == 0 {
        let nan = "nan".ptr();
        while i < 3 && (c | 32) == (unsafe nan[i]) as i32 {
            if i < 2 {
                c = f.get();
            }
            i += 1;
        }
    }
    if i == 3 {
        if f.get() != 40 {
            f.unget();
            return NAN;
        }
        i = 1;
        loop {
            c = f.get();
            if (c as u32).wrapping_sub(48) < 10 || (c as u32).wrapping_sub(65) < 26 || (c as u32).wrapping_sub(97) < 26 || c == 95 {
                i += 1;
                continue;
            }
            if c == 41 {
                return NAN;
            }
            f.unget();
            if !pok {
                f.set_err(EINVAL);
                f.bad = true;
                return 0.0;
            }
            while i > 0 {
                f.unget();
                i -= 1;
            }
            return NAN;
        }
    }
    if i != 0 {
        f.unget();
        f.set_err(EINVAL);
        f.bad = true;
        return 0.0;
    }
    if c == 48 {
        c = f.get();
        if (c | 32) == 120 {
            return hexfloat(f, bits, emin, sign, pok);
        }
        f.unget();
        c = 48;
    }
    return decfloat(f, c, bits, emin, sign, pok);
}

/// Parses an `f64` floating-point number from `s`, storing the stop pointer in `*end`.
const fn ctz32(x: usize) u32 {
    return if x == 0 {
        32u32
    } else {
        x.trailing_zeros() as u32
    };
}

const fn pntz(p: &[usize; 2]) u32 {
    let r = ctz32(p[0].wrapping_sub(1));
    if r != 0 {
        return r;
    }
    let r2 = 32 + ctz32(p[1]);
    if r2 != 32 {
        return r2;
    }
    return 0;
}

const fn shl2(p: &mut [usize; 2], n0: u32) {
    let mut n = n0;
    if n >= 32 {
        n -= 32;
        p[1] = p[0];
        p[0] = 0;
    }
    p[1] = p[1].wrapping_shl(n) | p[0].wrapping_shr(32 - n);
    p[0] = p[0].wrapping_shl(n);
}

const fn shr2(p: &mut [usize; 2], n0: u32) {
    let mut n = n0;
    if n >= 32 {
        n -= 32;
        p[0] = p[1];
        p[1] = 0;
    }
    p[0] = p[0].wrapping_shr(n) | p[1].wrapping_shl(32 - n);
    p[1] = p[1].wrapping_shr(n);
}

const fn cycle(width: usize, ar: &mut [*mut u8; 57], n: usize) {
    if n < 2 {
        return;
    }
    let mut tmp = [0u8; 256];
    let mut w = width;
    let mut off: usize = 0;
    while w != 0 {
        let l = if w < 256 {
            w
        } else {
            256usize
        };
        copy(&mut tmp[0], unsafe (ar[0] + off), l);
        for i in 0..n - 1 {
            copy(unsafe (ar[i] + off), unsafe (ar[i + 1] + off), l);
        }
        copy(unsafe (ar[n - 1] + off), &tmp[0], l);
        off += l;
        w -= l;
    }
}

fn sift(head0: *mut u8, width: usize, cmp: fn(*const void, *const void) i32, pshift0: i32, lp: &[usize; 48]) {
    let mut ar = [null as *mut u8; 57];
    let mut head = head0;
    let mut pshift = pshift0;
    let mut i: usize = 1;
    ar[0] = head;
    while pshift > 1 {
        let rt = unsafe (head - width);
        let lf = unsafe (head - width - lp[(pshift - 2) as usize]);
        if cmp(ar[0], lf) >= 0 && cmp(ar[0], rt) >= 0 {
            break;
        }
        if cmp(lf, rt) >= 0 {
            ar[i] = lf;
            i += 1;
            head = lf;
            pshift -= 1;
        } else {
            ar[i] = rt;
            i += 1;
            head = rt;
            pshift -= 2;
        }
    }
    cycle(width, &mut ar, i);
}

fn trinkle(
    head0: *mut u8,
    width: usize,
    cmp: fn(*const void, *const void) i32,
    pp: &[usize; 2],
    pshift0: i32,
    trusty0: bool,
    lp: &[usize; 48],
) {
    let mut ar = [null as *mut u8; 57];
    let mut p = [pp[0], pp[1]];
    let mut head = head0;
    let mut pshift = pshift0;
    let mut trusty = trusty0;
    let mut i: usize = 1;
    ar[0] = head;
    while p[0] != 1 || p[1] != 0 {
        let stepson = unsafe (head - lp[pshift as usize]);
        if cmp(stepson, ar[0]) <= 0 {
            break;
        }
        if !trusty && pshift > 1 {
            let rt = unsafe (head - width);
            let lf = unsafe (head - width - lp[(pshift - 2) as usize]);
            if cmp(rt, stepson) >= 0 || cmp(lf, stepson) >= 0 {
                break;
            }
        }
        ar[i] = stepson;
        i += 1;
        head = stepson;
        let trail = pntz(&p);
        shr2(&mut p, trail);
        pshift += trail as i32;
        trusty = false;
    }
    if !trusty {
        cycle(width, &mut ar, i);
        sift(head, width, cmp, pshift, lp);
    }
}

/// Sorts `n` elements of `width` bytes at `base` in place using comparator `cmp`.
pub(package) fn qsort_impl(base: *mut void, n: usize, width: usize, cmp: fn(*const void, *const void) i32) {
    let size = width * n;
    if size == 0 {
        return;
    }
    let mut lp = [0usize; 48];
    let mut p = [1usize, 0usize];
    let mut pshift: i32 = 1;
    let mut head = base as *mut u8;
    let high = unsafe (head + (size - width));
    lp[0] = width;
    lp[1] = width;
    let mut i: usize = 2;
    while i < 48 {
        lp[i] = lp[i - 2].wrapping_add(lp[i - 1]).wrapping_add(width);
        if lp[i] >= size {
            break;
        }
        i += 1;
    }
    while head < high {
        if (p[0] & 3) == 3 {
            sift(head, width, cmp, pshift, &lp);
            shr2(&mut p, 2);
            pshift += 2;
        } else {
            if lp[(pshift - 1) as usize] >= high as usize - head as usize {
                trinkle(head, width, cmp, &p, pshift, false, &lp);
            } else {
                sift(head, width, cmp, pshift, &lp);
            }
            if pshift == 1 {
                shl2(&mut p, 1);
                pshift = 0;
            } else {
                shl2(&mut p, (pshift - 1) as u32);
                pshift = 1;
            }
        }
        p[0] |= 1;
        head = unsafe (head + width);
    }
    trinkle(head, width, cmp, &p, pshift, false, &lp);
    while pshift != 1 || p[0] != 1 || p[1] != 0 {
        if pshift <= 1 {
            let trail = pntz(&p);
            shr2(&mut p, trail);
            pshift += trail as i32;
        } else {
            shl2(&mut p, 2);
            pshift -= 2;
            p[0] ^= 7;
            shr2(&mut p, 1);
            trinkle(unsafe (head - lp[pshift as usize] - width), width, cmp, &p, pshift + 1, true, &lp);
            shl2(&mut p, 1);
            p[0] |= 1;
            trinkle(unsafe (head - width), width, cmp, &p, pshift, true, &lp);
        }
        head = unsafe (head - width);
    }
}

/// Binary-searches sorted array `base[0..n]` of `width`-byte elements for `key` via `cmp`.
pub(package) fn bsearch_impl(
    key: *const void,
    base: *const void,
    n: usize,
    width: usize,
    cmp: fn(*const void, *const void) i32,
) *mut void {
    let mut b = base as *const u8;
    let mut nel = n;
    while nel > 0 {
        let t = unsafe (b + width * (nel / 2));
        let s = cmp(key, t);
        if s < 0 {
            nel /= 2;
        } else if s > 0 {
            b = unsafe (t + width);
            nel -= nel / 2 + 1;
        } else {
            return cast_mut(t);
        }
    }
    return null;
}
