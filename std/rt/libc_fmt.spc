// WASI libc signal/errno tables, calendar/strftime formatting, and printf formatting engine.
import std::rt::libc_scan as *;

pub(package) const SIG_DEFAULT: [u8; 32] = [
    4,
    2,
    2,
    1,
    1,
    1,
    1,
    1,
    1,
    2,
    2,
    1,
    2,
    2,
    2,
    2,
    2,
    0,
    0,
    3,
    3,
    3,
    3,
    0,
    1,
    1,
    2,
    2,
    0,
    2,
    2,
    1,
];
pub(package) const SIG_NAMES: [str<'static>; 65] = [
    "Unknown signal",
    "Hangup",
    "Interrupt",
    "Quit",
    "Illegal instruction",
    "Trace/breakpoint trap",
    "Aborted",
    "Bus error",
    "Arithmetic exception",
    "Killed",
    "User defined signal 1",
    "Segmentation fault",
    "User defined signal 2",
    "Broken pipe",
    "Alarm clock",
    "Terminated",
    "Stack fault",
    "Child process status",
    "Continued",
    "Stopped (signal)",
    "Stopped",
    "Stopped (tty input)",
    "Stopped (tty output)",
    "Urgent I/O condition",
    "CPU time limit exceeded",
    "File size limit exceeded",
    "Virtual timer expired",
    "Profiling timer expired",
    "Window changed",
    "I/O possible",
    "Power failure",
    "Bad system call",
    "RT32",
    "RT33",
    "RT34",
    "RT35",
    "RT36",
    "RT37",
    "RT38",
    "RT39",
    "RT40",
    "RT41",
    "RT42",
    "RT43",
    "RT44",
    "RT45",
    "RT46",
    "RT47",
    "RT48",
    "RT49",
    "RT50",
    "RT51",
    "RT52",
    "RT53",
    "RT54",
    "RT55",
    "RT56",
    "RT57",
    "RT58",
    "RT59",
    "RT60",
    "RT61",
    "RT62",
    "RT63",
    "RT64",
];

extern "C" "time.h" {
    pub struct tm {
        pub tm_sec: i32,
        pub tm_min: i32,
        pub tm_hour: i32,
        pub tm_mday: i32,
        pub tm_mon: i32,
        pub tm_year: i32,
        pub tm_wday: i32,
        pub tm_yday: i32,
        pub tm_isdst: i32,
        @import("__tm_gmtoff")
        pub gmtoff: i32,
        @import("__tm_zone")
        pub zone: *const char,
        @import("__tm_nsec")
        pub nsec: i32,
    }
}
const LEAPOCH: i64 = 946684800 + 86400 * (31 + 29);
const DAYS_PER_400Y: i64 = 365 * 400 + 97;
const DAYS_PER_100Y: i64 = 365 * 100 + 24;
const DAYS_PER_4Y: i64 = 365 * 4 + 1;
pub(package) const fn secs_to_tm(t: i64, out: &mut tm) bool {
    let days_in_month = [31, 30, 31, 30, 31, 31, 30, 31, 30, 31, 31, 29];
    if t < INT_MIN as i64 * 31622400 || t > INT_MAX as i64 * 31622400 {
        return false;
    }
    let secs = t - LEAPOCH;
    let mut days = secs / 86400;
    let mut remsecs = (secs % 86400) as i32;
    if remsecs < 0 {
        remsecs += 86400;
        days -= 1;
    }
    let mut wday = ((3 + days) % 7) as i32;
    if wday < 0 {
        wday += 7;
    }
    let mut qc_cycles = (days / DAYS_PER_400Y) as i32;
    let mut remdays = (days % DAYS_PER_400Y) as i32;
    if remdays < 0 {
        remdays += DAYS_PER_400Y as i32;
        qc_cycles -= 1;
    }
    let mut c_cycles = remdays / DAYS_PER_100Y as i32;
    if c_cycles == 4 {
        c_cycles -= 1;
    }
    remdays -= c_cycles * DAYS_PER_100Y as i32;
    let mut q_cycles = remdays / DAYS_PER_4Y as i32;
    if q_cycles == 25 {
        q_cycles -= 1;
    }
    remdays -= q_cycles * DAYS_PER_4Y as i32;
    let mut remyears = remdays / 365;
    if remyears == 4 {
        remyears -= 1;
    }
    remdays -= remyears * 365;
    let leap = (remyears == 0 && (q_cycles != 0 || c_cycles == 0)) as i32;
    let mut yday = remdays + 31 + 28 + leap;
    if yday >= 365 + leap {
        yday -= 365 + leap;
    }
    let mut years = remyears as i64 + 4 * q_cycles as i64 + 100 * c_cycles as i64 + 400 * qc_cycles as i64;
    let mut months: i32 = 0;
    while unsafe days_in_month[months as usize] <= remdays {
        remdays -= unsafe days_in_month[months as usize];
        months += 1;
    }
    if months >= 10 {
        months -= 12;
        years += 1;
    }
    if years + 100 > INT_MAX as i64 || years + 100 < INT_MIN as i64 {
        return false;
    }
    out.tm_year = (years + 100) as i32;
    out.tm_mon = months + 2;
    out.tm_mday = remdays + 1;
    out.tm_wday = wday;
    out.tm_yday = yday;
    out.tm_hour = remsecs / 3600;
    out.tm_min = remsecs / 60 % 60;
    out.tm_sec = remsecs % 60;
    return true;
}

const fn year_to_secs(year: i64, is_leap: &mut bool) i64 {
    if (year as u64).wrapping_sub(2) <= 136 {
        let y = year as i32;
        let mut leaps = y - 68 >> 2;
        if (y - 68 & 3) == 0 {
            leaps -= 1;
            *is_leap = true;
        } else {
            *is_leap = false;
        }
        return 31536000 * (y - 70) as i64 + 86400 * leaps as i64;
    }
    let mut cycles = ((year - 100) / 400) as i32;
    let mut rem = ((year - 100) % 400) as i32;
    if rem < 0 {
        cycles -= 1;
        rem += 400;
    }
    let mut centuries: i32 = 0;
    let mut leaps: i32 = 0;
    if rem == 0 {
        *is_leap = true;
    } else {
        if rem >= 200 {
            if rem >= 300 {
                centuries = 3;
                rem -= 300;
            } else {
                centuries = 2;
                rem -= 200;
            }
        } else if rem >= 100 {
            centuries = 1;
            rem -= 100;
        }
        if rem == 0 {
            *is_leap = false;
        } else {
            leaps = rem / 4;
            rem %= 4;
            *is_leap = rem == 0;
        }
    }
    leaps += 97 * cycles + 24 * centuries - (*is_leap) as i32;
    return (year - 100) * 31536000 + leaps as i64 * 86400 + 946684800 + 86400;
}

pub(package) const fn tm_to_secs(t: &tm) i64 {
    let mut year = t.tm_year as i64;
    let mut month = t.tm_mon;
    if month >= 12 || month < 0 {
        let mut adj = month / 12;
        month %= 12;
        if month < 0 {
            adj -= 1;
            month += 12;
        }
        year += adj;
    }
    let mut is_leap = false;
    let mut s = year_to_secs(year, &mut is_leap);
    let through = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334];
    s += (unsafe through[month as usize]) as i64 * 86400;
    if is_leap && month >= 2 {
        s += 86400;
    }
    s += 86400 * (t.tm_mday as i64 - 1);
    s += 3600 * t.tm_hour as i64;
    s += 60 * t.tm_min as i64;
    s += t.tm_sec;
    return s;
}

/// Converts Unix timestamp `*t` into UTC broken-down calendar time in static storage.
const fn tm_is_leap(y0: i32) bool {
    let mut y = y0;
    if y > INT_MAX - 1900 {
        y -= 2000;
    }
    y += 1900;
    return y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
}

const fn week_num(t: &tm) i32 {
    let wday = t.tm_wday as u32;
    let yday = t.tm_yday as u32;
    let mut val = (yday.wrapping_add(7).wrapping_sub(wday.wrapping_add(6) % 7) / 7) as i32;
    if wday.wrapping_add(371).wrapping_sub(yday).wrapping_sub(2) % 7 <= 2 {
        val += 1;
    }
    if val == 0 {
        val = 52;
        let dec31 = wday.wrapping_add(7).wrapping_sub(yday).wrapping_sub(1) % 7;
        if dec31 == 4 || dec31 == 5 && tm_is_leap(t.tm_year % 400 - 1) {
            val += 1;
        }
    } else if val == 53 {
        let jan1 = wday.wrapping_add(371).wrapping_sub(yday) % 7;
        if jan1 != 4 && (jan1 != 3 || !tm_is_leap(t.tm_year)) {
            val = 1;
        }
    }
    return val;
}

const DAY_NAMES: [str<'static>; 7] = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"];
const MONTH_NAMES: [str<'static>; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];
const ABDAY_NAMES: [str<'static>; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
const ABMON_NAMES: [str<'static>; 12] = [
    "Jan",
    "Feb",
    "Mar",
    "Apr",
    "May",
    "Jun",
    "Jul",
    "Aug",
    "Sep",
    "Oct",
    "Nov",
    "Dec",
];

// Formats a single `strftime` conversion specifier `f` from `t` using optional padding flag
// `pad` (`'-'`, `'_'`, `'0'`, or `0` for specifier default). Writes formatted text into `s`
// when needed, sets `*l` to the byte length, and returns a pointer to the output slice (or `null`).
const fn strftime_fmt_i64(dst: *mut u8, cap: usize, val: i64, width: usize, pad: u8, force_plus: bool) usize {
    let mut tmp = [0u8; 32];
    let neg = val < 0;
    let mag = if neg {
        0u64.wrapping_sub(val as u64)
    } else {
        val as u64
    };
    let end = unsafe ((&mut tmp[0]) as *mut u8 + 32);
    let mut start = fmt_u(mag, end);
    if start == end {
        start = unsafe (start - 1);
        unsafe *start = 48;
    }
    let dlen = end as usize - start as usize;
    let sign: u8 = if neg {
        45u8
    } else if force_plus {
        43u8
    } else {
        0u8
    };
    let slen = if sign != 0 {
        1usize
    } else {
        0usize
    };
    let mut n: usize = 0;
    let total = dlen + slen;
    let pad_n = if pad != 45 && width > total {
        width - total
    } else {
        0usize
    };
    if pad == 95 {
        for _ in 0..pad_n {
            if n + 1 < cap {
                unsafe dst[n] = 32;
                n += 1;
            }
        }
    }
    if sign != 0 && n + 1 < cap {
        unsafe dst[n] = sign;
        n += 1;
    }
    if pad != 45 && pad != 95 {
        for _ in 0..pad_n {
            if n + 1 < cap {
                unsafe dst[n] = 48;
                n += 1;
            }
        }
    }
    for i in 0..dlen {
        if n + 1 < cap {
            unsafe dst[n] = unsafe start[i];
            n += 1;
        }
    }
    if n < cap {
        unsafe dst[n] = 0;
    }
    return n;
}

fn strftime_one(s: &mut [u8; 100], l: &mut usize, f: u8, t: &tm, pad: u8) *const u8 {
    let mut val: i64 = 0;
    let mut width: i32 = 2;
    let mut def_pad: u8 = 48;
    let mut text: *const u8 = "-".ptr();
    let mut nested: *const u8 = null;
    let mut number = true;
    // Dispatch specifier into string lookup (`text`), recursive pattern (`nested`), or integer (`val`).
    if f == 97 || f == 65 {
        number = false;
        if t.tm_wday as u32 <= 6 {
            text = if f == 97 {
                ABDAY_NAMES[t.tm_wday as usize].ptr()
            } else {
                DAY_NAMES[t.tm_wday as usize].ptr()
            };
        }
    } else if f == 104 || f == 98 || f == 66 {
        number = false;
        if t.tm_mon as u32 <= 11 {
            text = if f == 66 {
                MONTH_NAMES[t.tm_mon as usize].ptr()
            } else {
                ABMON_NAMES[t.tm_mon as usize].ptr()
            };
        }
    } else if f == 99 {
        nested = "%a %b %e %T %Y".ptr();
    } else if f == 67 {
        val = (1900 + t.tm_year as i64) / 100;
    } else if f == 101 || f == 100 {
        if f == 101 {
            def_pad = 95;
        }
        val = t.tm_mday;
    } else if f == 68 {
        nested = "%m/%d/%y".ptr();
    } else if f == 70 {
        nested = "%Y-%m-%d".ptr();
    } else if f == 103 || f == 71 {
        val = t.tm_year as i64 + 1900;
        if t.tm_yday < 3 && week_num(t) != 1 {
            val -= 1;
        } else if t.tm_yday > 360 && week_num(t) == 1 {
            val += 1;
        }
        if f == 103 {
            val %= 100;
        } else {
            width = 4;
        }
    } else if f == 72 {
        val = t.tm_hour;
    } else if f == 73 {
        val = t.tm_hour;
        if val == 0 {
            val = 12;
        } else if val > 12 {
            val -= 12;
        }
    } else if f == 106 {
        val = t.tm_yday as i64 + 1;
        width = 3;
    } else if f == 109 {
        val = t.tm_mon as i64 + 1;
    } else if f == 77 {
        val = t.tm_min;
    } else if f == 110 {
        *l = 1;
        return "\n".ptr();
    } else if f == 112 {
        number = false;
        text = if t.tm_hour >= 12 {
            "PM".ptr()
        } else {
            "AM".ptr()
        };
    } else if f == 114 {
        nested = "%I:%M:%S %p".ptr();
    } else if f == 82 {
        nested = "%H:%M".ptr();
    } else if f == 115 {
        val = tm_to_secs(t) - t.gmtoff as i64;
        width = 1;
    } else if f == 83 {
        val = t.tm_sec;
    } else if f == 116 {
        *l = 1;
        return "\t".ptr();
    } else if f == 84 {
        nested = "%H:%M:%S".ptr();
    } else if f == 117 {
        val = if t.tm_wday != 0 {
            t.tm_wday
        } else {
            7i64
        };
        width = 1;
    } else if f == 85 {
        val = (t.tm_yday as u32).wrapping_add(7).wrapping_sub(t.tm_wday as u32) / 7;
    } else if f == 87 {
        val = (t.tm_yday as u32).wrapping_add(7).wrapping_sub((t.tm_wday as u32).wrapping_add(6) % 7) / 7;
    } else if f == 86 {
        val = week_num(t);
    } else if f == 119 {
        val = t.tm_wday;
        width = 1;
    } else if f == 120 {
        nested = "%m/%d/%y".ptr();
    } else if f == 88 {
        nested = "%H:%M:%S".ptr();
    } else if f == 121 {
        val = (t.tm_year as i64 + 1900) % 100;
        if val < 0 {
            val = 0 - val;
        }
    } else if f == 89 {
        val = t.tm_year as i64 + 1900;
        if val >= 10000 {
            *l = strftime_fmt_i64(&mut s[0], 100, val, 0, 45, true);
            return &s[0];
        }
        width = 4;
    } else if f == 122 {
        if t.tm_isdst < 0 {
            *l = 0;
            return "".ptr();
        }
        let off = t.gmtoff / 3600 * 100 + t.gmtoff % 3600 / 60;
        *l = strftime_fmt_i64(&mut s[0], 100, off, 5, 48, true);
        return &s[0];
    } else if f == 90 {
        if t.tm_isdst < 0 {
            *l = 0;
            return "".ptr();
        }
        number = false;
        text = t.zone as *const u8;
    } else if f == 37 {
        *l = 1;
        return "%".ptr();
    } else {
        return null;
    }
    // Finalize recursive format, literal string, or width-padded integer formatting.
    if nested != null {
        *l = strftime_into(&mut s[0], 100, nested, t);
        if *l == 0 {
            return null;
        }
        return &s[0];
    }
    if !number {
        *l = strlen_impl(text as *const char);
        return text;
    }
    let p = if pad != 0 {
        pad
    } else {
        def_pad
    };
    let w = if width > 0 {
        width as usize
    } else {
        0usize
    };
    *l = strftime_fmt_i64(&mut s[0], 100, val, w, p, false);
    return &s[0];
}

pub(package) fn strftime_into(s: *mut u8, n: usize, f0: *const u8, t: &tm) usize {
    let mut f = f0;
    let mut l: usize = 0;
    let mut buf = [0u8; 100];
    while l < n {
        let c = unsafe f[0];
        if c == 0 {
            unsafe s[l] = 0;
            return l;
        }
        if c != 37 {
            unsafe s[l] = c;
            l += 1;
            f = unsafe (f + 1);
            continue;
        }
        f = unsafe (f + 1);
        let mut pad: u8 = 0;
        if unsafe f[0] == 45 || unsafe f[0] == 95 || unsafe f[0] == 48 {
            pad = unsafe f[0];
            f = unsafe (f + 1);
        }
        let plus = unsafe f[0] == 43;
        if plus {
            f = unsafe (f + 1);
        }
        let mut p = f;
        let mut width: usize = 0;
        while unsafe p[0] >= 48 && unsafe p[0] <= 57 {
            width = width.wrapping_mul(10).wrapping_add((unsafe p[0] - 48) as usize);
            p = unsafe (p + 1);
        }
        let pc = unsafe p[0];
        if pc == 67 || pc == 70 || pc == 71 || pc == 89 {
            if width == 0 && p != f {
                width = 1;
            }
        } else {
            width = 0;
        }
        f = p;
        if unsafe f[0] == 69 || unsafe f[0] == 79 {
            f = unsafe (f + 1);
        }
        let mut k: usize = 0;
        let mut tx = strftime_one(&mut buf, &mut k, unsafe f[0], t, pad);
        if tx == null {
            break;
        }
        if width != 0 {
            if unsafe tx[0] == 43 || unsafe tx[0] == 45 {
                tx = unsafe (tx + 1);
                k -= 1;
            }
            while unsafe tx[0] == 48 && ((unsafe tx[1]) as u32).wrapping_sub(48) < 10 {
                tx = unsafe (tx + 1);
                k -= 1;
            }
            if width < k {
                width = k;
            }
            let mut d: usize = 0;
            while ((unsafe tx[d]) as u32).wrapping_sub(48) < 10 {
                d += 1;
            }
            let lim: usize = if pc == 67 {
                3
            } else {
                5
            };
            if t.tm_year < -1900 {
                unsafe s[l] = 45;
                l += 1;
                width -= 1;
            } else if plus && d + (width - k) >= lim {
                unsafe s[l] = 43;
                l += 1;
                width -= 1;
            }
            while width > k && l < n {
                unsafe s[l] = 48;
                l += 1;
                width -= 1;
            }
        }
        if k > n - l {
            k = n - l;
        }
        copy(unsafe (s + l), tx, k);
        l += k;
        f = unsafe (f + 1);
    }
    if n != 0 {
        if l == n {
            l = n - 1;
        }
        unsafe s[l] = 0;
    }
    return 0;
}

pub(package) const ERR_MSG: [str<'static>; 77] = [
    "Success",
    "Argument list too long",
    "Permission denied",
    "Address in use",
    "Address not available",
    "Address family not supported by protocol",
    "Resource temporarily unavailable",
    "Operation already in progress",
    "Bad file descriptor",
    "Bad message",
    "Resource busy",
    "Operation canceled",
    "No child process",
    "Connection aborted",
    "Connection refused",
    "Connection reset by peer",
    "Resource deadlock would occur",
    "Destination address required",
    "Domain error",
    "Quota exceeded",
    "File exists",
    "Bad address",
    "File too large",
    "Host is unreachable",
    "Identifier removed",
    "Illegal byte sequence",
    "Operation in progress",
    "Interrupted system call",
    "Invalid argument",
    "I/O error",
    "Socket is connected",
    "Is a directory",
    "Symbolic link loop",
    "No file descriptors available",
    "Too many links",
    "Message too large",
    "Multihop attempted",
    "Filename too long",
    "Network is down",
    "Connection reset by network",
    "Network unreachable",
    "Too many open files in system",
    "No buffer space available",
    "No such device",
    "No such file or directory",
    "Exec format error",
    "No locks available",
    "Link has been severed",
    "Out of memory",
    "No message of desired type",
    "Protocol not available",
    "No space left on device",
    "Function not implemented",
    "Socket not connected",
    "Not a directory",
    "Directory not empty",
    "State not recoverable",
    "Not a socket",
    "Not supported",
    "Not a tty",
    "No such device or address",
    "Value too large for data type",
    "Previous owner died",
    "Operation not permitted",
    "Broken pipe",
    "Protocol error",
    "Protocol not supported",
    "Protocol wrong type for socket",
    "Result not representable",
    "Read-only file system",
    "Invalid seek",
    "No such process",
    "Stale file handle",
    "Operation timed out",
    "Text file busy",
    "Cross-device link",
    "Capabilities insufficient",
];

// Sink abstraction shared by `fprintf` (`f != null`) and `snprintf`/`vsprintf` (`buf != null`).
pub(package) struct Out {
    pub(package) f: *mut void,
    pub(package) write_fn: fn(*mut void, *const u8, usize),
    pub(package) buf: *mut u8,
    pub(package) cap: usize,
    // Total bytes written (or truncated count when `buf` fills).
    pub(package) len: usize,
}

pub(package) fn out(o: &mut Out, s: *const u8, l: usize) {
    if o.f != null {
        o.write_fn(o.f, s, l);
        return;
    }
    if o.len < o.cap {
        let n = if l < o.cap - o.len {
            l
        } else {
            o.cap - o.len
        };
        copy(unsafe (o.buf + o.len), s, n);
    }
    o.len += l;
}

const ALT_FORM: u32 = 1 << 3;
const ZERO_PAD: u32 = 1 << 16;
const LEFT_ADJ: u32 = 1 << 13;
const PAD_POS: u32 = 1;
const MARK_POS: u32 = 1 << 11;
const GROUPED: u32 = 1 << 7;
const FLAGMASK: u32 = ALT_FORM | ZERO_PAD | LEFT_ADJ | PAD_POS | MARK_POS | GROUPED;
const NL_ARGMAX: usize = 9;

pub(package) fn pad(o: &mut Out, c: u8, w: i32, l: i32, fl: u32) {
    if (fl & (LEFT_ADJ | ZERO_PAD)) != 0 || l >= w {
        return;
    }
    let mut n = (w - l) as usize;
    let mut b = [0u8; 256];
    fill(
        &mut b[0],
        c,
        if n > 256 {
            256usize
        } else {
            n
        },
    );
    while n >= 256 {
        out(o, &b[0], 256);
        n -= 256;
    }
    out(o, &b[0], n);
}

const XDIGITS: str<'static> = "0123456789ABCDEF";

const fn fmt_x(x0: u64, s0: *mut u8, lower: u8) *mut u8 {
    let mut s = s0;
    let mut x = x0;
    while x != 0 {
        s = unsafe (s - 1);
        unsafe *s = XDIGITS[(x & 15) as usize] | lower;
        x >>= 4;
    }
    return s;
}

const fn fmt_o(x0: u64, s0: *mut u8) *mut u8 {
    let mut s = s0;
    let mut x = x0;
    while x != 0 {
        s = unsafe (s - 1);
        unsafe *s = 48 + (x & 7) as u8;
        x >>= 3;
    }
    return s;
}

const DEC_PAIRS: str<'static> = "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";

const fn fmt_u(x0: u64, s0: *mut u8) *mut u8 {
    let mut s = s0;
    let mut x = x0;
    while x >= 100 {
        let q = x / 100;
        let r = x.wrapping_sub(q.wrapping_mul(100)).wrapping_mul(2) as usize;
        s = unsafe (s - 2);
        unsafe s[0] = DEC_PAIRS[r];
        unsafe s[1] = DEC_PAIRS[r + 1];
        x = q;
    }
    if x >= 10 {
        let r = x.wrapping_mul(2) as usize;
        s = unsafe (s - 2);
        unsafe s[0] = DEC_PAIRS[r];
        unsafe s[1] = DEC_PAIRS[r + 1];
    } else if x != 0 {
        s = unsafe (s - 1);
        unsafe *s = 48u8.wrapping_add(x as u8);
    }
    return s;
}

const fn imax(a: i32, b: i32) i32 {
    return if a > b {
        a
    } else {
        b
    };
}

const fn imin(a: i32, b: i32) i32 {
    return if a < b {
        a
    } else {
        b
    };
}

// Type-punning union reinterpreting `f64` bits as `u64` for float formatting.
const BIG: usize = 160;
const BIG_TOP: usize = BIG - 54;

// Musl-derived exact `printf` floating-point formatter supporting `%a/%A`, `%e/%E`, `%f/%F`,
// and `%g/%G`. Uses base-`10^9` big-integer arithmetic in `big[0..BIG]` for exact round-to-even
// decimal conversion and returns the total printed width (or `-1` on `INT_MAX` overflow).
fn fmt_fp(o: &mut Out, y0: f64, w: i32, p0: i32, fl: u32, t0: i32) i32 {
    let mut big = [0u32; BIG];
    let mut p = p0;
    let mut t = t0;
    let prefixes = "-0X+0X 0X-0x+0x 0x".ptr();
    let mut prefix: usize = 0;
    let mut pl: i32 = 1;
    // Extract sign, exponent, and normalized 53-bit significand; handle `inf`/`nan` immediately.
    let bits = Bits64 { f: y0 };
    let ybits = bits.u;
    let neg = ybits >> 63 != 0;
    if neg {} else if (fl & MARK_POS) != 0 {
        prefix = 3;
    } else if (fl & PAD_POS) != 0 {
        prefix = 6;
    } else {
        prefix = 1;
        pl = 0;
    }
    let ex = (ybits >> 52 & 0x7ff) as i32;
    let fr = ybits & 0xFFFFFFFFFFFFF;
    if ex == 0x7ff {
        let lower = (t & 32) != 0;
        let mut s = if lower {
            "inf"
        } else {
            "INF"
        };
        if fr != 0 {
            s = if lower {
                "nan"
            } else {
                "NAN"
            };
        }
        pad(o, 32, w, 3 + pl, fl & ~ZERO_PAD);
        out(o, unsafe (prefixes + prefix), pl as usize);
        out(o, s.ptr(), 3);
        pad(o, 32, w, 3 + pl, fl ^ LEFT_ADJ);
        return imax(w, 3 + pl);
    }
    let mut m: u64 = 0;
    let mut e2: i32 = 0;
    if ex != 0 {
        m = fr | 0x10000000000000;
        e2 = ex - 1023;
    } else if fr != 0 {
        m = fr;
        e2 = -1022;
        while m < 0x10000000000000 {
            m <<= 1;
            e2 -= 1;
        }
    }
    let mut buf = [0u8; 9 + 28];
    let bufp = (&mut buf[0]) as *mut u8;
    let mut ebuf0 = [0u8; 12];
    let ebuf = unsafe ((&mut ebuf0[0]) as *mut u8 + 12);
    // Hexadecimal float format (`%a`/`%A`): round significand nibbles directly and emit `0xh.hhhp±e`.
    if (t | 32) == 97 {
        if (t & 32) != 0 {
            prefix += 9;
        }
        pl += 2;
        if p >= 0 && p < 13 {
            let drop = (52 - 4 * p) as u64;
            let q = m >> drop;
            let r = m & (1u64 << drop) - 1;
            let half = 1u64 << drop - 1;
            m = q << drop;
            if r > half || r == half && (q & 1) != 0 {
                m += 1u64 << drop;
            }
        }
        let mut estr = fmt_u(
            if e2 < 0 {
                (0 - e2) as u64
            } else {
                e2 as u64
            },
            ebuf,
        );
        if estr == ebuf {
            estr = unsafe (estr - 1);
            unsafe *estr = 48;
        }
        estr = unsafe (estr - 1);
        unsafe *estr = if e2 < 0 {
            45u8
        } else {
            43u8
        };
        estr = unsafe (estr - 1);
        unsafe *estr = (t + 15) as u8;
        let elen = (ebuf as usize - estr as usize) as i32;
        let mut s = bufp;
        let lead = m >> 52;
        let mut frac = m & 0xFFFFFFFFFFFFF;
        unsafe *s = XDIGITS[lead as usize] | (t & 32) as u8;
        s = unsafe (s + 1);
        if frac != 0 || p > 0 || (fl & ALT_FORM) != 0 {
            unsafe *s = 46;
            s = unsafe (s + 1);
        }
        while frac != 0 {
            unsafe *s = XDIGITS[(frac >> 48) as usize] | (t & 32) as u8;
            s = unsafe (s + 1);
            frac = frac << 4 & 0xFFFFFFFFFFFFF;
        }
        let slen = (s as usize - bufp as usize) as i32;
        if p > INT_MAX - 2 - elen - pl {
            return -1;
        }
        let l = if p != 0 && slen - 2 < p {
            p + 2 + elen
        } else {
            slen + elen
        };
        pad(o, 32, w, pl + l, fl);
        out(o, unsafe (prefixes + prefix), pl as usize);
        pad(o, 48, w, pl + l, fl ^ ZERO_PAD);
        out(o, bufp, slen as usize);
        pad(o, 48, l - elen - slen, 0, 0);
        out(o, estr, elen as usize);
        pad(o, 32, w, pl + l, fl ^ LEFT_ADJ);
        return imax(w, pl + l);
    }
    // Decimal formats (`%e/%f/%g`): convert `m * 2^e2` into base-10^9 limbs `big[a..z]` with radix at `r`.
    if p < 0 {
        p = 6;
    }
    let mut a: usize = 0;
    if m != 0 {
        e2 -= 28;
    }
    if e2 >= 0 {
        a = BIG_TOP;
    }
    let r = a;
    let mut z = a;
    big[z] = (m >> 24) as u32;
    z += 1;
    let mut rem = m & 0xFFFFFF;
    let mut den: u32 = 24;
    while rem != 0 {
        let v = rem * 1953125;
        if den <= 9 {
            big[z] = (v << 9 - den) as u32;
            z += 1;
            rem = 0;
        } else {
            den -= 9;
            big[z] = (v >> den) as u32;
            z += 1;
            rem = v & (1u64 << den) - 1;
        }
    }
    while e2 > 0 {
        let mut carry: u32 = 0;
        let sh = imin(29, e2) as u64;
        let mut d = z;
        while d > a {
            d -= 1;
            let x = (big[d] as u64 << sh) + carry as u64;
            big[d] = (x % 1000000000) as u32;
            carry = (x / 1000000000) as u32;
        }
        if carry != 0 {
            a -= 1;
            big[a] = carry;
        }
        while z > a && big[z - 1] == 0 {
            z -= 1;
        }
        e2 -= sh as i32;
    }
    while e2 < 0 {
        let mut carry: u32 = 0;
        let sh = imin(9, 0 - e2) as u32;
        let need = 1 + (p as usize + 37 + 8) / 9;
        for d in a..z {
            let rm = big[d] & (1u32 << sh) - 1;
            big[d] = (big[d] >> sh) + carry;
            carry = (1000000000u32 >> sh) * rm;
        }
        if big[a] == 0 {
            a += 1;
        }
        if carry != 0 {
            big[z] = carry;
            z += 1;
        }
        let b = if (t | 32) == 102 {
            r
        } else {
            a
        };
        if z - b > need {
            z = b + need;
        }
        e2 += sh as i32;
    }
    // Determine base-10 exponent `e`, perform round-half-to-even at precision `p`, and select `%g` form.
    let mut e: i32 = 0;
    if a < z {
        e = (9 * (r as isize - a as isize)) as i32;
        let mut i: u32 = 10;
        while big[a] >= i {
            i *= 10;
            e += 1;
        }
    }
    let mut j = p - ((t | 32) != 102) as i32 * e - ((t | 32) == 103 && p != 0) as i32;
    if j as isize < 9 * (z as isize - r as isize - 1) {
        let dq = (j + 9 * 16384) / 9 - 16384;
        let d = (r as isize + 1 + dq as isize) as usize;
        j += 9 * 16384;
        j %= 9;
        let mut i: u32 = 10;
        j += 1;
        while j < 9 {
            i *= 10;
            j += 1;
        }
        let x = big[d] % i;
        if x != 0 || d + 1 != z {
            let odd = (big[d] / i & 1) != 0 || i == 1000000000 && d > a && (big[d - 1] & 1) != 0;
            let up = if x < i / 2 {
                false
            } else if x == i / 2 && d + 1 == z {
                odd
            } else {
                true
            };
            big[d] -= x;
            if up {
                big[d] += i;
                let mut dd = d;
                while big[dd] > 999999999 {
                    big[dd] = 0;
                    if dd == a {
                        a -= 1;
                        big[a] = 0;
                    }
                    dd -= 1;
                    big[dd] += 1;
                }
                e = (9 * (r as isize - a as isize)) as i32;
                let mut i2: u32 = 10;
                while big[a] >= i2 {
                    i2 *= 10;
                    e += 1;
                }
            }
        }
        if z > d + 1 {
            z = d + 1;
        }
    }
    while z > a && big[z - 1] == 0 {
        z -= 1;
    }
    if (t | 32) == 103 {
        if p == 0 {
            p += 1;
        }
        if p > e && e >= -4 {
            t -= 1;
            p -= e + 1;
        } else {
            t -= 2;
            p -= 1;
        }
        if (fl & ALT_FORM) == 0 {
            let mut tz: i32 = 9;
            if z > a && big[z - 1] != 0 {
                tz = 0;
                let mut i: u32 = 10;
                while big[z - 1] % i == 0 {
                    i *= 10;
                    tz += 1;
                }
            }
            let words = (9 * (z as isize - r as isize - 1)) as i32;
            if (t | 32) == 102 {
                p = imin(p, imax(0, words - tz));
            } else {
                p = imin(p, imax(0, words + e - tz));
            }
        }
    }
    // Compute final field width, emit padding/sign/digits/exponent for fixed or scientific form.
    let dot = (p != 0 || (fl & ALT_FORM) != 0) as i32;
    if p > INT_MAX - 1 - dot {
        return -1;
    }
    let mut l = 1 + p + dot;
    let mut estr = ebuf;
    if (t | 32) == 102 {
        if e > INT_MAX - l {
            return -1;
        }
        if e > 0 {
            l += e;
        }
    } else {
        estr = fmt_u(
            if e < 0 {
                (0 - e) as u64
            } else {
                e as u64
            },
            ebuf,
        );
        while ebuf as usize - estr as usize < 2 {
            estr = unsafe (estr - 1);
            unsafe *estr = 48;
        }
        estr = unsafe (estr - 1);
        unsafe *estr = if e < 0 {
            45u8
        } else {
            43u8
        };
        estr = unsafe (estr - 1);
        unsafe *estr = t as u8;
        let elen = (ebuf as usize - estr as usize) as i32;
        if elen > INT_MAX - l {
            return -1;
        }
        l += elen;
    }
    if l > INT_MAX - pl {
        return -1;
    }
    pad(o, 32, w, pl + l, fl);
    out(o, unsafe (prefixes + prefix), pl as usize);
    pad(o, 48, w, pl + l, fl ^ ZERO_PAD);
    let b9 = unsafe (bufp + 9);
    if (t | 32) == 102 {
        if a > r {
            a = r;
        }
        let mut d = a;
        while d <= r {
            let mut s = fmt_u(big[d], b9);
            if d != a {
                while s > bufp {
                    s = unsafe (s - 1);
                    unsafe *s = 48;
                }
            } else if s == b9 {
                s = unsafe (s - 1);
                unsafe *s = 48;
            }
            out(o, s, b9 as usize - s as usize);
            d += 1;
        }
        if p != 0 || (fl & ALT_FORM) != 0 {
            out(o, ".".ptr(), 1);
        }
        while d < z && p > 0 {
            let mut s = fmt_u(big[d], b9);
            while s > bufp {
                s = unsafe (s - 1);
                unsafe *s = 48;
            }
            out(o, s, imin(9, p) as usize);
            d += 1;
            p -= 9;
        }
        pad(o, 48, p + 9, 9, 0);
    } else {
        if z <= a {
            z = a + 1;
        }
        let mut d = a;
        while d < z && p >= 0 {
            let mut s = fmt_u(big[d], b9);
            if s == b9 {
                s = unsafe (s - 1);
                unsafe *s = 48;
            }
            if d != a {
                while s > bufp {
                    s = unsafe (s - 1);
                    unsafe *s = 48;
                }
            } else {
                out(o, s, 1);
                s = unsafe (s + 1);
                if p > 0 || (fl & ALT_FORM) != 0 {
                    out(o, ".".ptr(), 1);
                }
            }
            let left = (b9 as usize - s as usize) as i32;
            out(o, s, imin(left, p) as usize);
            p -= left;
            d += 1;
        }
        pad(o, 48, p + 18, 18, 0);
        out(o, estr, ebuf as usize - estr as usize);
    }
    pad(o, 32, w, pl + l, fl ^ LEFT_ADJ);
    return imax(w, pl + l);
}

const PF_STATES: [u8; 464] = [
    25,
    0,
    10,
    0,
    25,
    25,
    25,
    0,
    0,
    0,
    0,
    5,
    0,
    0,
    0,
    0,
    0,
    0,
    9,
    0,
    0,
    0,
    0,
    11,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    25,
    0,
    17,
    10,
    25,
    25,
    25,
    3,
    10,
    7,
    0,
    1,
    27,
    9,
    11,
    24,
    0,
    0,
    9,
    6,
    11,
    0,
    0,
    11,
    0,
    6,
    25,
    0,
    0,
    0,
    25,
    25,
    25,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    14,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    25,
    0,
    10,
    13,
    25,
    25,
    25,
    0,
    13,
    0,
    0,
    2,
    0,
    9,
    14,
    0,
    0,
    0,
    9,
    0,
    14,
    0,
    0,
    14,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    12,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    19,
    0,
    0,
    0,
    0,
    19,
    0,
    0,
    0,
    0,
    9,
    12,
    0,
    0,
    0,
    0,
    0,
    12,
    0,
    0,
    12,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    16,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    15,
    0,
    0,
    0,
    4,
    15,
    0,
    0,
    0,
    0,
    9,
    16,
    0,
    0,
    0,
    0,
    0,
    16,
    0,
    0,
    16,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    18,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    17,
    0,
    0,
    0,
    0,
    17,
    0,
    0,
    0,
    0,
    9,
    18,
    0,
    0,
    0,
    0,
    0,
    18,
    0,
    0,
    18,
    0,
    0,
    26,
    0,
    0,
    0,
    26,
    26,
    26,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    26,
    0,
    0,
    0,
    26,
    26,
    26,
    0,
    0,
    0,
    0,
    0,
    0,
    9,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    20,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    23,
    0,
    0,
    0,
    0,
    23,
    0,
    0,
    0,
    0,
    9,
    20,
    0,
    0,
    0,
    0,
    0,
    20,
    0,
    0,
    20,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    22,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    21,
    0,
    0,
    0,
    0,
    21,
    0,
    0,
    0,
    0,
    9,
    22,
    0,
    0,
    0,
    0,
    0,
    22,
    0,
    0,
    22,
    0,
    0,
];

const S_BARE: u32 = 0;
const S_LPRE: u32 = 1;
const S_LLPRE: u32 = 2;
const S_HPRE: u32 = 3;
const S_HHPRE: u32 = 4;
const S_ZTPRE: u32 = 6;
const S_JPRE: u32 = 7;
const S_STOP: u32 = 8;
const S_PTR: u32 = 9;
const S_INT: u32 = 10;
const S_UINT: u32 = 11;
const S_ULLONG: u32 = 12;
const S_LONG: u32 = 13;
const S_ULONG: u32 = 14;
const S_SHORT: u32 = 15;
const S_USHORT: u32 = 16;
const S_CHAR: u32 = 17;
const S_UCHAR: u32 = 18;
const S_LLONG: u32 = 19;
const S_SIZET: u32 = 20;
const S_IMAX: u32 = 21;
const S_UMAX: u32 = 22;
const S_PDIFF: u32 = 23;
const S_UIPTR: u32 = 24;
const S_DBL: u32 = 25;
const S_LDBL: u32 = 26;
const S_NOARG: u32 = 27;

// Variant slot holding one popped `va_arg` value for POSIX `$` positional `printf` arguments.
pub(package) struct Arg {
    pub(package) i: u64,
    pub(package) f: f64,
}

fn pop_arg(ty: u32, ap: &mut va_list) Arg {
    let mut a = Arg { i: 0, f: 0.0 };
    if ty == S_PTR || ty == S_UIPTR {
        a.i = ((unsafe va_arg(*ap, *mut void)) as usize) as u64;
    } else if ty == S_INT {
        a.i = ((unsafe va_arg(*ap, i32)) as i64) as u64;
    } else if ty == S_UINT {
        a.i = unsafe va_arg(*ap, u32);
    } else if ty == S_LONG || ty == S_PDIFF {
        a.i = ((unsafe va_arg(*ap, isize)) as i64) as u64;
    } else if ty == S_ULONG || ty == S_SIZET {
        a.i = (unsafe va_arg(*ap, usize)) as u64;
    } else if ty == S_ULLONG || ty == S_UMAX {
        a.i = unsafe va_arg(*ap, u64);
    } else if ty == S_LLONG || ty == S_IMAX {
        a.i = (unsafe va_arg(*ap, i64)) as u64;
    } else if ty == S_SHORT {
        a.i = (((unsafe va_arg(*ap, i32)) as i16) as i64) as u64;
    } else if ty == S_USHORT {
        a.i = (unsafe va_arg(*ap, i32)) as u16;
    } else if ty == S_CHAR {
        a.i = (((unsafe va_arg(*ap, i32)) as i8) as i64) as u64;
    } else if ty == S_UCHAR {
        a.i = (unsafe va_arg(*ap, i32)) as u8;
    } else if ty == S_DBL {
        a.f = unsafe va_arg(*ap, f64);
    }
    return a;
}

const fn getint(s: &mut *const u8) i32 {
    let mut i: i32 = 0;
    while isdigit_impl(unsafe (*s)[0]) != 0 {
        let d = (unsafe (*s)[0] - 48) as i32;
        if i < 0 {} else if i > INT_MAX / 10 || d > INT_MAX - 10 * i {
            i = -1;
        } else {
            i = 10 * i + d;
        }
        *s = unsafe (*s + 1);
    }
    return i;
}

fn wc_byte(wc: i32, mb: *mut u8, utf8: bool, set_err: fn(i32)) i32 {
    let u = wc as u32;
    if u < 0x80 {
        unsafe mb[0] = u as u8;
        return 1;
    }
    if !utf8 {
        if u.wrapping_sub(0xdf80) < 0x80 {
            unsafe mb[0] = u as u8;
            return 1;
        }
    } else if u < 0x800 {
        unsafe mb[0] = (0xc0 | u >> 6) as u8;
        unsafe mb[1] = (0x80 | u & 0x3f) as u8;
        return 2;
    } else if u < 0xd800 || u.wrapping_sub(0xe000) < 0x2000 {
        unsafe mb[0] = (0xe0 | u >> 12) as u8;
        unsafe mb[1] = (0x80 | u >> 6 & 0x3f) as u8;
        unsafe mb[2] = (0x80 | u & 0x3f) as u8;
        return 3;
    } else if u.wrapping_sub(0x10000) < 0x100000 {
        unsafe mb[0] = (0xf0 | u >> 18) as u8;
        unsafe mb[1] = (0x80 | u >> 12 & 0x3f) as u8;
        unsafe mb[2] = (0x80 | u >> 6 & 0x3f) as u8;
        unsafe mb[3] = (0x80 | u & 0x3f) as u8;
        return 4;
    }
    set_err(25);
    return -1;
}

// Two-pass musl-derived `printf` engine. When `o0 == null`, scans `fmt` to validate and
// populate `nl_type`/`nl_arg` for `%n$` positional arguments; when `o0 != null`, formats all
// literal spans and conversions into `*o0` and returns total byte count (or `-1` on error).
pub(package) fn printf_core(
    o0: *mut Out,
    fmt: *const char,
    ap: &mut va_list,
    nl_arg: *mut Arg,
    nl_type: *mut u32,
    utf8: bool,
    err_str: *const u8,
    set_err: fn(i32),
) i32 {
    let mut s = fmt as *const u8;
    let mut l10n = false;
    let mut cnt: i32 = 0;
    let mut l: i32 = 0;
    let mut buf = [0u8; 55];
    let bufp = (&mut buf[0]) as *mut u8;
    let prefixes = "-+   0X0x".ptr();
    loop {
        if l > INT_MAX - cnt {
            set_err(EOVERFLOW);
            return -1;
        }
        cnt += l;
        if unsafe s[0] == 0 {
            break;
        }
        // Emit literal text and collapsed `%%` runs up to the next conversion specifier.
        let a0 = s;
        while unsafe s[0] != 0 && unsafe s[0] != 37 {
            s = unsafe (s + 1);
        }
        let mut zl = s;
        while unsafe s[0] == 37 && unsafe s[1] == 37 {
            zl = unsafe (zl + 1);
            s = unsafe (s + 2);
        }
        let lit = zl as usize - a0 as usize;
        if lit > (INT_MAX - cnt) as usize {
            set_err(EOVERFLOW);
            return -1;
        }
        l = lit as i32;
        if o0 != null {
            out(unsafe &mut *o0, a0, lit);
        }
        if l != 0 {
            continue;
        }
        // Parse optional positional index (`%n$`), flags, width, precision, and length/specifier DFA.
        let argpos: i32 = if isdigit_impl(unsafe s[1]) != 0 && unsafe s[2] == 36 {
            l10n = true;
            let v = (unsafe s[1] - 48) as i32;
            s = unsafe (s + 3);
            v
        } else {
            s = unsafe (s + 1);
            -1
        };
        let mut fl: u32 = 0;
        while ((unsafe s[0]) as u32).wrapping_sub(32) < 32 && (FLAGMASK & 1u32 << (unsafe s[0]) as u32 - 32) != 0 {
            fl |= 1u32 << (unsafe s[0]) as u32 - 32;
            s = unsafe (s + 1);
        }
        let mut w: i32 = 0;
        if unsafe s[0] == 42 {
            if isdigit_impl(unsafe s[1]) != 0 && unsafe s[2] == 36 {
                l10n = true;
                let k = (unsafe s[1] - 48) as usize;
                unsafe nl_type[k] = S_INT;
                w = (unsafe nl_arg[k].i) as i32;
                s = unsafe (s + 3);
            } else if !l10n {
                w = if o0 != null {
                    unsafe va_arg(*ap, i32)
                } else {
                    0
                };
                s = unsafe (s + 1);
            } else {
                set_err(EINVAL);
                return -1;
            }
            if w < 0 {
                fl |= LEFT_ADJ;
                w = w.wrapping_neg();
            }
        } else {
            w = getint(&mut s);
            if w < 0 {
                set_err(EOVERFLOW);
                return -1;
            }
        }
        let mut p: i32 = -1;
        let mut xp = false;
        if unsafe s[0] == 46 && unsafe s[1] == 42 {
            if isdigit_impl(unsafe s[2]) != 0 && unsafe s[3] == 36 {
                let k = (unsafe s[2] - 48) as usize;
                unsafe nl_type[k] = S_INT;
                p = (unsafe nl_arg[k].i) as i32;
                s = unsafe (s + 4);
            } else if !l10n {
                p = if o0 != null {
                    unsafe va_arg(*ap, i32)
                } else {
                    0
                };
                s = unsafe (s + 2);
            } else {
                set_err(EINVAL);
                return -1;
            }
            xp = p >= 0;
        } else if unsafe s[0] == 46 {
            s = unsafe (s + 1);
            p = getint(&mut s);
            xp = true;
        }
        let mut st: u32 = 0;
        let mut ps: u32 = 0;
        loop {
            let c = (unsafe s[0]) as u32;
            if c.wrapping_sub(65) > 57 {
                set_err(EINVAL);
                return -1;
            }
            ps = st;
            st = PF_STATES[(st * 58 + c - 65) as usize];
            s = unsafe (s + 1);
            if st.wrapping_sub(1) >= S_STOP {
                break;
            }
        }
        if st == 0 {
            set_err(EINVAL);
            return -1;
        }
        let mut arg = Arg { i: 0, f: 0.0 };
        if st == S_NOARG {
            if argpos >= 0 {
                set_err(EINVAL);
                return -1;
            }
        } else if argpos >= 0 {
            unsafe nl_type[argpos as usize] = st;
            arg = unsafe nl_arg[argpos as usize];
        } else if o0 != null {
            if st == S_LDBL {
                set_err(EINVAL);
                return -1;
            }
            arg = pop_arg(st, ap);
        } else {
            return 0;
        }
        if o0 == null {
            continue;
        }
        // Format the resolved argument according to specifier `t` (`%n`, integers, strings, wide, float).
        let o = unsafe &mut *o0;
        let zend = unsafe (bufp + 55);
        let mut a: *const u8 = zend;
        let mut zz: *const u8 = zend;
        let mut prefix: usize = 0;
        let mut pl: i32 = 0;
        let mut t = (unsafe *(s - 1)) as i32;
        if ps != 0 && (t & 15) == 3 {
            t &= ~32;
        }
        if (fl & LEFT_ADJ) != 0 {
            fl &= ~ZERO_PAD;
        }
        let mut numeric = false;
        if t == 110 {
            let q = arg.i as usize;
            if ps == S_BARE {
                unsafe *addr_mut::<i32>(q) = cnt;
            } else if ps == S_LPRE {
                unsafe *addr_mut::<isize>(q) = cnt as isize;
            } else if ps == S_LLPRE {
                unsafe *addr_mut::<i64>(q) = cnt;
            } else if ps == S_HPRE {
                unsafe *addr_mut::<u16>(q) = cnt as u16;
            } else if ps == S_HHPRE {
                unsafe *addr_mut::<u8>(q) = cnt as u8;
            } else if ps == S_ZTPRE {
                unsafe *addr_mut::<usize>(q) = cnt as usize;
            } else if ps == S_JPRE {
                unsafe *addr_mut::<u64>(q) = cnt as u64;
            }
            l = 0;
            continue;
        } else if t == 112 || t == 120 || t == 88 {
            if t == 112 {
                if p >= 0 {
                    p = imax(p, 8);
                }
                t = 120;
                fl |= ALT_FORM;
            }
            a = fmt_x(arg.i, zend, (t & 32) as u8);
            if arg.i != 0 && (fl & ALT_FORM) != 0 {
                prefix = (t >> 4) as usize;
                pl = 2;
            }
            numeric = true;
        } else if t == 111 {
            a = fmt_o(arg.i, zend);
            let len = (zend as usize - a as usize) as i32;
            if (fl & ALT_FORM) != 0 && p < len + 1 {
                p = len + 1;
            }
            numeric = true;
        } else if t == 100 || t == 105 || t == 117 {
            if t != 117 {
                pl = 1;
                if arg.i > 0x7FFFFFFFFFFFFFFF {
                    arg.i = arg.i.wrapping_neg();
                } else if (fl & MARK_POS) != 0 {
                    prefix = 1;
                } else if (fl & PAD_POS) != 0 {
                    prefix = 2;
                } else {
                    pl = 0;
                }
            }
            a = fmt_u(arg.i, zend);
            numeric = true;
        } else if t == 99 {
            p = 1;
            unsafe *(zend - 1) = arg.i as u8;
            a = unsafe (zend - 1);
            fl &= ~ZERO_PAD;
        } else if t == 109 || t == 115 {
            a = if t == 109 {
                err_str
            } else if arg.i != 0 {
                (arg.i as usize) as *const u8
            } else {
                "(null)".ptr()
            };
            let lim = if p < 0 {
                INT_MAX as usize
            } else {
                p as usize
            };
            zz = unsafe (a + strnlen_impl(a as *const char, lim));
            if p < 0 && unsafe zz[0] != 0 {
                set_err(EOVERFLOW);
                return -1;
            }
            p = (zz as usize - a as usize) as i32;
            fl &= ~ZERO_PAD;
        } else if t == 67 || t == 83 {
            let mut wc = [0i32; 2];
            let mut ws = (arg.i as usize) as *const i32;
            if t == 67 {
                wc[0] = arg.i as i32;
                ws = &wc[0];
                p = -1;
            }
            let mut mb = [0u8; 4];
            let mut i: usize = 0;
            let mut ml: i32 = 0;
            let lim = (p as u32) as usize;
            let mut wp = ws;
            while i < lim && unsafe wp[0] != 0 {
                ml = wc_byte(unsafe wp[0], &mut mb[0], utf8, set_err);
                if ml < 0 || ml as usize > lim - i {
                    break;
                }
                wp = unsafe (wp + 1);
                i += ml as usize;
            }
            if ml < 0 {
                return -1;
            }
            if i > INT_MAX as usize {
                set_err(EOVERFLOW);
                return -1;
            }
            p = i as i32;
            pad(o, 32, w, p, fl);
            let mut k: usize = 0;
            wp = ws;
            while k < p as usize && unsafe wp[0] != 0 {
                let n = wc_byte(unsafe wp[0], &mut mb[0], utf8, set_err);
                if k + n as usize > p as usize {
                    break;
                }
                out(o, &mb[0], n as usize);
                wp = unsafe (wp + 1);
                k += n as usize;
            }
            pad(o, 32, w, p, fl ^ LEFT_ADJ);
            l = imax(w, p);
            continue;
        } else {
            if xp && p < 0 {
                set_err(EOVERFLOW);
                return -1;
            }
            l = fmt_fp(o, arg.f, w, p, fl, t);
            if l < 0 {
                set_err(EOVERFLOW);
                return -1;
            }
            continue;
        }
        if numeric {
            if xp && p < 0 {
                set_err(EOVERFLOW);
                return -1;
            }
            if xp {
                fl &= ~ZERO_PAD;
            }
            if arg.i == 0 && p == 0 {
                a = zend;
            } else {
                p = imax(p, (zend as usize - a as usize) as i32 + (arg.i == 0) as i32);
            }
        }
        let len = (zz as usize - a as usize) as i32;
        if p < len {
            p = len;
        }
        if p > INT_MAX - pl {
            set_err(EOVERFLOW);
            return -1;
        }
        if w < pl + p {
            w = pl + p;
        }
        if w > INT_MAX - cnt {
            set_err(EOVERFLOW);
            return -1;
        }
        pad(o, 32, w, pl + p, fl);
        out(o, unsafe (prefixes + prefix), pl as usize);
        pad(o, 48, w, pl + p, fl ^ ZERO_PAD);
        pad(o, 48, p, len, 0);
        out(o, a, len as usize);
        pad(o, 32, w, pl + p, fl ^ LEFT_ADJ);
        l = w;
    }
    // Pass 1 exit: populate `nl_arg[1..=N]` from `ap` in order and reject gaps in positional indices.
    if o0 != null {
        return cnt;
    }
    if !l10n {
        return 0;
    }
    let mut i: usize = 1;
    while i <= NL_ARGMAX && unsafe nl_type[i] != 0 {
        if unsafe nl_type[i] == S_LDBL {
            set_err(EINVAL);
            return -1;
        }
        unsafe nl_arg[i] = pop_arg(unsafe nl_type[i], ap);
        i += 1;
    }
    while i <= NL_ARGMAX && unsafe nl_type[i] == 0 {
        i += 1;
    }
    if i <= NL_ARGMAX {
        set_err(EINVAL);
        return -1;
    }
    return 1;
}
