// The frozen C symbol-naming authority for the streaming backend: every symbol regenerates from
// the pools alone. Inputs are concrete, pool-local types under an empty substitution frame;
// resolution happens before naming, never inside it. Renders outside the frozen subset refuse
// (false) instead of guessing.
import ast::ast as *;
import ir::layout as lay;
import lexer::token as tok;
import module::loader as loader;
import graph::items as gitems;
import ir::interp as iri;
import ir::cpu_features as cf;
import stdlib;
import std::parallel::arc;

// The C spelling of a builtin in declarations (usize is size_t, NOT uintptr_t; c32/c64 are the
// _Complex pair). "void" doubles as the fallback.
pub(package) const fn bt_c_decl(b: BuiltinType) str<'static> {
    return switch b {
        BT_BOOL => "bool",
        BT_CHAR => "char",
        BT_I8 => "int8_t",
        BT_I16 => "int16_t",
        BT_I32 => "int32_t",
        BT_I64 => "int64_t",
        BT_ISIZE => "intptr_t",
        BT_U8 => "uint8_t",
        BT_U16 => "uint16_t",
        BT_U32 => "uint32_t",
        BT_U64 => "uint64_t",
        BT_USIZE => "size_t",
        BT_F32 => "float",
        BT_F64 => "double",
        BT_C32 => "float _Complex",
        BT_C64 => "double _Complex",
        BT_VALIST => "va_list",
        _ => "void",
    };
}

// Names an identifier cannot keep in C: keywords plus the <iso646.h> alternative-token macros
// (the runtime header includes it, so `and` would expand to `&&`).
/// True when `s` is a C keyword or a reserved C library identifier the emitter must rename.
pub(package) const fn c_keyword(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    let c0 = s.byte_at(0);
    if c0 == b'N' {
        return s == "NULL";
    }
    if c0 == b'_' {
        return s == "_Bool" || s == "_Complex" || s == "_Atomic" || s == "_Noreturn" || s == "_Generic" || s == "_Static_assert" || s == "_Thread_local";
    }
    if c0 == b'a' {
        return s == "auto" || s == "and" || s == "and_eq";
    }
    if c0 == b'b' {
        return s == "break" || s == "bool" || s == "bitand" || s == "bitor";
    }
    if c0 == b'c' {
        return s == "case" || s == "char" || s == "const" || s == "continue" || s == "compl";
    }
    if c0 == b'd' {
        return s == "default" || s == "do" || s == "double";
    }
    if c0 == b'e' {
        return s == "else" || s == "enum" || s == "extern";
    }
    if c0 == b'f' {
        return s == "float" || s == "for" || s == "false";
    }
    if c0 == b'g' {
        return s == "goto";
    }
    if c0 == b'i' {
        return s == "if" || s == "inline" || s == "int";
    }
    if c0 == b'l' {
        return s == "long";
    }
    if c0 == b'n' {
        return s == "not" || s == "not_eq";
    }
    if c0 == b'o' {
        return s == "or" || s == "or_eq";
    }
    if c0 == b'r' {
        return s == "register" || s == "restrict" || s == "return";
    }
    if c0 == b's' {
        return s == "short" || s == "signed" || s == "sizeof" || s == "static" || s == "struct" || s == "switch";
    }
    if c0 == b't' {
        return s == "typedef" || s == "true";
    }
    if c0 == b'u' {
        return s == "union" || s == "unsigned";
    }
    if c0 == b'v' {
        return s == "void" || s == "volatile";
    }
    if c0 == b'w' {
        return s == "while";
    }
    if c0 == b'x' {
        return s == "xor" || s == "xor_eq";
    }
    return false;
}

// `v` as its low and high limbs, `x` between: the spelling of a const form's coefficient.
fn push_i128_limbs(out: &mut String, v: &i128) {
    out.push_u64(v.limb(0));
    out.push_str("x");
    out.push_u64(v.limb(1));
}

/// Whether `s`, or `s` without some of its trailing underscores, satisfies the escape rule `rule`. A
/// symbol suffixed with `_` when this holds keeps the suffix injective: `sqrt` is `sqrt_`, so a name
/// `sqrt_` is `sqrt__`.
pub(package) fn escaped_stem<F: fn(str) bool>(s: str, rule: F) bool {
    for k in 0..s.len() + 1 {
        let n = s.len() - k;
        if rule(s.slice(0, n)) {
            return true;
        }
        if n == 0 || s.byte_at(n - 1) != b'_' {
            return false;
        }
    }
    return false;
}

// Whether byte `k` of `s` is an uppercase letter, or a digit when `digit` is set.
const fn upper_at(s: str, k: usize, digit: bool) bool {
    if k >= s.len() {
        return false;
    }
    let c = s.byte_at(k);
    return c >= b'A' && c <= b'Z' || digit && c >= b'0' && c <= b'9';
}

// Whether `s` is `prefix` followed by an uppercase letter.
const fn prefix_upper(s: str, prefix: str) bool {
    return s.starts_with(prefix) && upper_at(s, prefix.len(), false);
}

// Whether byte `k` of `s` is a lowercase letter.
const fn lower_at(s: str, k: usize) bool {
    return k < s.len() && s.byte_at(k) >= b'a' && s.byte_at(k) <= b'z';
}

/// True when `s` is a macro of the standard headers every generated TU includes (super_rt.h pulls in
/// all of them), or falls in a macro family the C standard reserves for those headers: an emitted
/// identifier with that spelling would expand. Function-like macros count too (the <tgmath.h> math
/// names, the <math.h> classifiers), since a function symbol or a call through a field spells the
/// name before `(`.
pub(package) const fn c_std_macro(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    let c0 = s.byte_at(0);
    if c0 >= b'A' && c0 <= b'Z' {
        if c0 == b'E' {
            // <errno.h> codes, EOF, EXIT_SUCCESS and EXIT_FAILURE.
            return upper_at(s, 1, true);
        }
        if s.starts_with("INT") || s.starts_with("UINT") {
            // <stdint.h> and <limits.h> limits and constant macros.
            return s.ends_with("_MAX") || s.ends_with("_MIN") || s.ends_with("_C") || s.ends_with("_WIDTH");
        }
        if s.starts_with("PRI") || s.starts_with("SCN") {
            // <inttypes.h> format macros.
            return lower_at(s, 3) || s.len() > 3 && s.byte_at(3) == b'X';
        }
        if s.starts_with("M_") {
            // <math.h> constants (M_PI, M_2_PI, ...).
            return upper_at(s, 2, true);
        }
        // <signal.h>, <locale.h>, <fenv.h>, <math.h>, <float.h>, <time.h>, <stdatomic.h>, <pthread.h>
        // and <dlfcn.h> families.
        if prefix_upper(s, "SIG") || prefix_upper(s, "SIG_") || prefix_upper(s, "LC_") || prefix_upper(s, "FE_") {
            return true;
        }
        if prefix_upper(s, "FP_") || prefix_upper(s, "MATH_") || prefix_upper(s, "FLT_") || prefix_upper(s, "DBL_") {
            return true;
        }
        if prefix_upper(s, "LDBL_") || prefix_upper(s, "TIME_") || prefix_upper(s, "ATOMIC_") {
            return true;
        }
        if prefix_upper(s, "PTHREAD_") || prefix_upper(s, "RTLD_") {
            return true;
        }
        return s == "I" || s == "NAN" || s == "INFINITY" || s == "HUGE_VAL" || s == "HUGE_VALF" || s == "HUGE_VALL" || s == "CMPLX" || s == "CMPLXF" || s == "CMPLXL" || s == "CHAR_BIT" || s == "CHAR_MIN" || s == "CHAR_MAX" || s == "SCHAR_MIN" || s == "SCHAR_MAX" || s == "UCHAR_MAX" || s == "SHRT_MIN" || s == "SHRT_MAX" || s == "USHRT_MAX" || s == "LONG_MIN" || s == "LONG_MAX" || s == "ULONG_MAX" || s == "LLONG_MIN" || s == "LLONG_MAX" || s == "ULLONG_MAX" || s == "MB_LEN_MAX" || s == "MB_CUR_MAX" || s == "SIZE_MAX" || s == "PTRDIFF_MIN" || s == "PTRDIFF_MAX" || s == "WCHAR_MIN" || s == "WCHAR_MAX" || s == "WINT_MIN" || s == "WINT_MAX" || s == "WEOF" || s == "DECIMAL_DIG" || s == "BUFSIZ" || s == "FILENAME_MAX" || s == "FOPEN_MAX" || s == "L_tmpnam" || s == "TMP_MAX" || s == "SEEK_SET" || s == "SEEK_CUR" || s == "SEEK_END" || s == "RAND_MAX" || s == "CLOCKS_PER_SEC" || s == "ONCE_FLAG_INIT" || s == "TSS_DTOR_ITERATIONS";
    }
    if c0 == b'_' {
        return s == "_Complex_I" || s == "_Imaginary_I" || s == "_IOFBF" || s == "_IOLBF" || s == "_IONBF";
    }
    if c0 == b'a' {
        if s.starts_with("atomic_") {
            // <stdatomic.h> generic functions.
            return lower_at(s, 7);
        }
        return s == "acos" || s == "asin" || s == "atan" || s == "acosh" || s == "asinh" || s == "atanh" || s == "atan2" || s == "assert" || s == "alignas" || s == "alignof";
    }
    if c0 == b'c' {
        return s == "cos" || s == "cosh" || s == "cbrt" || s == "ceil" || s == "copysign" || s == "carg" || s == "cimag" || s == "conj" || s == "cproj" || s == "creal" || s == "complex" || s == "ckd_add" || s == "ckd_sub" || s == "ckd_mul";
    }
    if c0 == b'e' {
        return s == "exp" || s == "exp2" || s == "expm1" || s == "erf" || s == "erfc" || s == "errno";
    }
    if c0 == b'f' {
        return s == "fabs" || s == "fdim" || s == "floor" || s == "fma" || s == "fmax" || s == "fmin" || s == "fmod" || s == "frexp" || s == "fpclassify";
    }
    if c0 == b'h' {
        return s == "hypot";
    }
    if c0 == b'i' {
        return s == "ilogb" || s == "imaginary" || s == "isfinite" || s == "isinf" || s == "isnan" || s == "isnormal" || s == "isgreater" || s == "isgreaterequal" || s == "isless" || s == "islessequal" || s == "islessgreater" || s == "isunordered";
    }
    if c0 == b'k' {
        return s == "kill_dependency";
    }
    if c0 == b'l' {
        return s == "log" || s == "log10" || s == "log1p" || s == "log2" || s == "logb" || s == "ldexp" || s == "lgamma" || s == "llrint" || s == "llround" || s == "lrint" || s == "lround";
    }
    if c0 == b'm' {
        return s == "math_errhandling" || s.starts_with("memory_order_") && lower_at(s, 13);
    }
    if c0 == b'n' {
        return s == "nearbyint" || s == "nextafter" || s == "nexttoward" || s == "noreturn";
    }
    if c0 == b'o' {
        return s == "offsetof";
    }
    if c0 == b'p' {
        return s == "pow";
    }
    if c0 == b'r' {
        return s == "remainder" || s == "remquo" || s == "rint" || s == "round";
    }
    if c0 == b's' {
        if s.starts_with("stdc_") {
            // <stdbit.h> generic macros.
            return lower_at(s, 5);
        }
        return s == "sin" || s == "sinh" || s == "sqrt" || s == "scalbn" || s == "scalbln" || s == "signbit" || s == "stdin" || s == "stdout" || s == "stderr" || s == "static_assert";
    }
    if c0 == b't' {
        return s == "tan" || s == "tanh" || s == "tgamma" || s == "trunc" || s == "thread_local";
    }
    if c0 == b'v' {
        return s == "va_start" || s == "va_arg" || s == "va_end" || s == "va_copy";
    }
    return false;
}

// Function, object and type names the headers the emitted C includes (super_rt.h and __sc_fwd.h)
// declare at file scope: the C standard library plus the POSIX, BSD and GNU additions glibc and
// Apple's libc declare in those headers. Whitespace-separated; `Mangler::new` indexes them.
const C_LIB_NAMES: str<'static> = M"(cabs cabsf cabsl cacos cacosf cacosl cacosh cacoshf cacoshl carg cargf cargl casin casinf casinl
casinh casinhf casinhl catan catanf catanl catanh catanhf catanhl ccos ccosf ccosl ccosh ccoshf
ccoshl cexp cexpf cexpl cimag cimagf cimagl clog clogf clogl conj conjf conjl cpow cpowf cpowl cproj
cprojf cprojl creal crealf creall csin csinf csinl csinh csinhf csinhl csqrt csqrtf csqrtl ctan
ctanf ctanl ctanh ctanhf ctanhl
isalnum isalpha isblank iscntrl isdigit isgraph islower isprint ispunct isspace isupper isxdigit
tolower toupper isascii toascii isalnum_l isalpha_l isblank_l iscntrl_l isdigit_l isgraph_l
islower_l isprint_l ispunct_l isspace_l isupper_l isxdigit_l tolower_l toupper_l
dlopen dlsym dlclose dlerror dladdr Dl_info
feclearexcept fegetexceptflag feraiseexcept fesetexceptflag fetestexcept fegetround fesetround
fegetenv feholdexcept fesetenv feupdateenv fenv_t fexcept_t
imaxabs imaxdiv strtoimax strtoumax wcstoimax wcstoumax imaxdiv_t
setlocale localeconv lconv newlocale duplocale freelocale uselocale locale_t
acos acosf acosl asin asinf asinl atan atanf atanl atan2 atan2f atan2l cos cosf cosl sin sinf sinl
tan tanf tanl acosh acoshf acoshl asinh asinhf asinhl atanh atanhf atanhl cosh coshf coshl sinh
sinhf sinhl tanh tanhf tanhl exp expf expl exp2 exp2f exp2l expm1 expm1f expm1l frexp frexpf frexpl
ilogb ilogbf ilogbl ldexp ldexpf ldexpl log logf logl log10 log10f log10l log1p log1pf log1pl log2
log2f log2l logb logbf logbl modf modff modfl scalbn scalbnf scalbnl scalbln scalblnf scalblnl cbrt
cbrtf cbrtl fabs fabsf fabsl hypot hypotf hypotl pow powf powl sqrt sqrtf sqrtl erf erff erfl erfc
erfcf erfcl lgamma lgammaf lgammal tgamma tgammaf tgammal ceil ceilf ceill floor floorf floorl
nearbyint nearbyintf nearbyintl rint rintf rintl lrint lrintf lrintl llrint llrintf llrintl round
roundf roundl lround lroundf lroundl llround llroundf llroundl trunc truncf truncl fmod fmodf fmodl
remainder remainderf remainderl remquo remquof remquol copysign copysignf copysignl nan nanf nanl
nextafter nextafterf nextafterl nexttoward nexttowardf nexttowardl fdim fdimf fdiml fmax fmaxf fmaxl
fmin fminf fminl fma fmaf fmal float_t double_t j0 j1 jn y0 y1 yn lgamma_r gamma drem finite
significand scalb signgam
sched_yield sched_param sched_get_priority_max sched_get_priority_min sched_getparam sched_setparam
sched_getscheduler sched_setscheduler sched_rr_get_interval
signal raise sig_atomic_t kill killpg sigaction sigaddset sigdelset sigemptyset sigfillset
sigismember sigpending sigprocmask sigsuspend sigwait sigqueue sigaltstack siginterrupt sigset_t
siginfo_t stack_t sigval sigevent psignal psiginfo sighold sigignore sigpause sigrelse sigset
sigtimedwait sigwaitinfo pid_t uid_t ucontext_t mcontext_t
va_list
memory_order
size_t ptrdiff_t max_align_t wchar_t nullptr_t
FILE fpos_t off_t ssize_t remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf
fprintf fscanf printf scanf snprintf sprintf sscanf vfprintf vfscanf vprintf vscanf vsnprintf
vsprintf vsscanf fgetc fgets fputc fputs getc getchar putc putchar puts ungetc fread fwrite fgetpos
fseek fsetpos ftell rewind clearerr feof ferror perror gets stdin stdout stderr fdopen fileno popen
pclose getline getdelim dprintf vdprintf fmemopen open_memstream flockfile ftrylockfile funlockfile
getc_unlocked getchar_unlocked putc_unlocked putchar_unlocked fseeko ftello ctermid tempnam renameat
asprintf vasprintf fgetln funopen setbuffer setlinebuf
atof atoi atol atoll strtod strtof strtold strtol strtoll strtoul strtoull strfromd strfromf
strfroml rand srand aligned_alloc calloc free malloc realloc free_sized free_aligned_sized
memalignment abort atexit at_quick_exit exit _Exit getenv quick_exit system bsearch qsort abs labs
llabs div ldiv lldiv mblen mbtowc wctomb mbstowcs wcstombs div_t ldiv_t lldiv_t posix_memalign
setenv unsetenv putenv mkstemp mkdtemp mktemp realpath random srandom initstate setstate rand_r
drand48 erand48 lrand48 nrand48 mrand48 jrand48 srand48 seed48 lcong48 a64l l64a grantpt
posix_openpt ptsname unlockpt getsubopt ecvt fcvt gcvt valloc alloca arc4random arc4random_uniform
arc4random_buf reallocarray qsort_r getprogname setprogname
memcpy memmove memset memcmp memchr memccpy memset_explicit strcpy strncpy strcat strncat strcmp
strncmp strcoll strxfrm strchr strrchr strspn strcspn strpbrk strstr strtok strerror strlen strdup
strndup strnlen strtok_r strerror_r stpcpy stpncpy strsignal strcoll_l strxfrm_l strerror_l bcmp
bcopy bzero index rindex ffs ffsl ffsll strcasecmp strncasecmp strcasecmp_l strncasecmp_l strlcpy
strlcat strsep memmem strcasestr strnstr memset_s explicit_bzero
call_once once_flag
clock difftime mktime time timespec_get timespec_getres asctime ctime gmtime localtime strftime
clock_t time_t tm timespec timegm gmtime_r localtime_r asctime_r ctime_r nanosleep clock_gettime
clock_settime clock_getres clock_nanosleep clock_getcpuclockid strptime tzset tzname timezone
daylight getdate timer_create timer_delete timer_gettime timer_settime timer_getoverrun clockid_t
timer_t itimerspec strftime_l timelocal
mbrtoc16 c16rtomb mbrtoc32 c32rtomb mbrtoc8 c8rtomb char16_t char32_t char8_t mbstate_t
fwprintf fwscanf swprintf swscanf vfwprintf vfwscanf vswprintf vswscanf vwprintf vwscanf wprintf
wscanf fgetwc fgetws fputwc fputws fwide getwc getwchar putwc putwchar ungetwc wcstod wcstof wcstold
wcstol wcstoll wcstoul wcstoull wcscpy wcsncpy wmemcpy wmemmove wcscat wcsncat wcscmp wcscoll
wcsncmp wcsxfrm wmemcmp wcschr wcscspn wcspbrk wcsrchr wcsspn wcsstr wcstok wmemchr wcslen wmemset
wcsftime btowc wctob mbsinit mbrlen mbrtowc wcrtomb mbsrtowcs wcsrtombs wint_t wcsdup wcsnlen wcpcpy
wcpncpy wcscasecmp wcsncasecmp mbsnrtowcs wcsnrtombs open_wmemstream wcwidth wcswidth wcslcpy
wcslcat
iswalnum iswalpha iswblank iswcntrl iswdigit iswgraph iswlower iswprint iswpunct iswspace iswupper
iswxdigit iswctype wctype towlower towupper towctrans wctrans wctype_t wctrans_t)";

// The C_LIB_NAMES that Apple's libc and glibc declare only above the build's POSIX level (BSD and GNU
// additions, which `_POSIX_C_SOURCE=200809L` hides): a call through a header-less extern block needs its
// own prototype. Whitespace-separated.
const C_EXT_NAMES: str<'static> = M"(asprintf vasprintf fgetln funopen setbuffer setlinebuf arc4random arc4random_uniform
arc4random_buf reallocarray qsort_r getprogname setprogname strlcpy strlcat strsep memmem strcasestr strnstr
memset_s explicit_bzero timegm timelocal wcslcpy wcslcat)";

// Whether whitespace-separated `list` holds the word `w`.
const fn word_in(list: str, w: str) bool {
    let mut i: usize = 0;
    while i + w.len() <= list.len() {
        let end = i + w.len();
        if list.slice(i, end) == w && (end == list.len() || list.byte_at(end) == b' ' || list.byte_at(end) == b'\n') {
            return true;
        }
        while i < list.len() && list.byte_at(i) != b' ' && list.byte_at(i) != b'\n' {
            i += 1;
        }
        i += 1;
    }
    return false;
}

// Whether `s` falls in a family the included headers reserve for their declarations: <threads.h>
// `cnd_`, `mtx_`, `thrd_` and `tss_` and <pthread.h> `pthread_`, each followed by a lowercase
// letter, and the <stdint.h> `int*_t` and `uint*_t` typedefs.
const fn c_lib_family(s: str) bool {
    if s.ends_with("_t") && (s.starts_with("int") || s.starts_with("uint")) {
        return true;
    }
    if s.starts_with("pthread_") {
        return lower_at(s, 8);
    }
    if s.starts_with("thrd_") {
        return lower_at(s, 5);
    }
    return (s.starts_with("mtx_") || s.starts_with("cnd_") || s.starts_with("tss_")) && lower_at(s, 4);
}

// Byte offset right past the LAST `::` (0 for single-segment paths).
const fn path_base_start(path: str) usize {
    let n = path.len();
    let mut at: usize = 0;
    let mut i: usize = 0;
    while i + 1 < n {
        if path.byte_at(i) == b':' && path.byte_at(i + 1) == b':' {
            at = i + 2;
            i = i + 2;
        } else {
            i = i + 1;
        }
    }
    return at;
}

/// A module basename with the module's index (sort key of the short-prefix table).
struct BaseIdx<'a> {
    pub(package) key: str<'a>,
    pub(package) idx: u32,
}

const fn base_idx_cmp(a: &BaseIdx, b: &BaseIdx) i32 {
    return a.key.cmp(&b.key);
}

/// The symbol-naming state of one emission: the substitution stack, memoized renders, and the
/// cross-TU use edges the writer prunes by.
pub(package) struct Mangler {
    pub(package) pkg: *const loader::Package,
    /// Prefixing is on only when the package holds more than one program module, not counting the
    /// runtime (the single-module build emits one standalone TU with bare names). The runtime's own
    /// symbols always take its prefix (`modpfx`).
    pub(package) mangle: bool,
    ph_global: loader::LookupHit,
    ph_box: loader::LookupHit, // the prelude `Box` (`niche`)
    /// `std::crypto::secret::Secret`, NODE_NONE when the package does not load its module.
    pub(package) secret: loader::LookupHit,
    nd: lay::NicheDecls, // the declarations whose values keep a niche (`niche`)
    // Per-module short-prefix verdicts (1 = short), a pure function of the package's module path
    // list, so every TU agrees: `short_ok` points into `short_own` (filled on first use) or into
    // the table of the mangler `share_short` took it from, which outlives this one.
    short_own: Vector<u8>,
    short_ok: *const u8,
    /// Instance suffix appended to closure symbols while a generic body instance emits (closures
    /// hoist per instantiation; the bare name would collide across instances in one TU). Only the
    /// closures DECLARED IN that instance take it: `clos_ids` lists them; a concrete closure
    /// passed IN as a type argument keeps its unsuffixed name.
    pub(package) clos_sfx: String,
    pub(package) clos_ids: Vector<NodeId>,
    /// Substitution stack for per-instance spelling: generic-param decl -> a CONCRETE pool type
    /// (module + TypeId, usually the instance's anchor pool). Innermost binding wins.
    pub(package) subs: Vector<MSub>,
    // Bumped on every change of `subs`: a spelling under an unchanged stack is the same text.
    subs_gen: u64,
    // The frames `hide_from` lifted off `subs` while a binding's payload is read under its own env.
    hidden: Vector<MSub>,
    /// Every TYPE_DYN whose C spelling was rendered: the backend drains this into `SC_DYN_<stem>`
    /// typedef blocks (the fat value + vtable types every dyn spelling presumes).
    pub(package) dyn_reqs: Vector<DynReq>,
    /// Every array wrapper struct a pointer spelling named (`ptr_wraps`), once per mangler: the
    /// assembly defines each in its element's definition header.
    pub(package) wrap_reqs: Vector<WrapReq>,
    wrap_seen: Set<u64>,
    /// Every result pack a spelling named (`ret_pack`), once per mangler: `elem` is its C name,
    /// `body` its typedef and definition. The assembly gives each its own definition header.
    pub(package) pack_reqs: Vector<WrapReq>,
    pack_seen: Set<u64>,
    /// `@emit_macro` template mode: an UNRESOLVED generic param spells as its own name in C types
    /// and as `<paste>_SCM_<name>` in mangles (byte 1 marks a `##` for the template rewriter).
    pub(package) macro_on: bool,
    /// A keyed method's stem (`keyed_sym`): every generic param and const form spells as its pattern
    /// (`_P<name>`), never through the substitution stack, so a call and the instance body spell the
    /// same stem whatever their environments bind; the instance's arguments follow the stem.
    pat_params: bool,
    /// Cross-TU spelling edges as two bit matrices (modpfx marks one per spelling, far too hot
    /// for a hashed set): one row per context (modules, the package-level row, then one per
    /// owner module's instance shard), one bit per owner module. `used_types` when the context
    /// spelled a type name of the owner (it needs the owner's complete types), `used_syms` for
    /// any other symbol (it needs the owner's prototypes); `um_word` reads them. A row takes
    /// its words on its first edge (an emitter shard fills a few of the 2n + 1 rows):
    /// `um_slot[row]` is 1 + the row's first word, 0 for a row with no edge.
    um_slot: Vector<u32>,
    used_types: Vector<u64>,
    used_syms: Vector<u64>,
    /// The aggregates each spelling context's C text uses, one log entry per record:
    /// `tn_row` is the context's row (as in `used_types`), `tn_key` the FNV of the C type name
    /// with bit 0 replaced: 1 when the text needs the complete type (a by-value spelling, a
    /// member access, a dereference, pointer arithmetic), 0 when only a pointer names it (the
    /// typedef line is enough). Unordered with repeats: the entries of one row form a set.
    /// Recorded only while `tn_on`.
    pub(package) tn_key: Vector<u64>,
    pub(package) tn_row: Vector<u32>,
    pub(package) tn_on: bool,
    /// The build plans backend entries (`cbe::simd_enabled`): a vector of 2 to 16 bytes holds a C
    /// vector (`vec_pack`), so the C ABI passes it in one register. Without, the C has no vector
    /// extension.
    pub(package) vec_regs: bool,
    /// The widest vector the build's own features hold in one register: 16 bytes, 32 with AVX, 64 with
    /// AVX-512F (`vec_def`). Every function of the build has those features, so caller and callee
    /// agree on the C ABI of a vector that wide.
    pub(package) vec_reg_bytes: u64,
    tn_seen: Vector<u64>, // direct-mapped filter over (row, key): most spellings repeat a recent one
    tn_pre: Vector<u64>, // direct-mapped filter over (row, concrete pool type, kind): skips the name hash
    tn_memo: Map<u64, u64>, // (module, decl) or concrete (module, type) -> C name FNV
    tn_buf: String, // spelling scratch of the name keys
    ptr_depth: u32, // nesting of pointee spellings: a type spelled below a pointer needs no definition
    arr_const: bool, // `param_ctype` is spelling an array: the next array declarator qualifies its elements `const`
    /// Nesting of the C type spellers: a module prefix spelled inside one names a type.
    pub(package) type_depth: u32,
    /// Nesting of the symbol-segment spellers (`type_m`, `inst_name`, `dyn_stem`) outside a C
    /// type: a module prefix spelled inside one is part of a symbol name, not a C use of the
    /// type or symbol, so it records no edge (the enclosing symbol records its owner).
    seg_depth: u32,
    // `type_name` spells a value's own C type: a top-level variant pattern type is its enum's.
    own_top: bool,
    /// Spare declarator buffers for `fn_ptr_ctype` (one taken per nesting level, returned empty).
    fp_bufs: Vector<String>,
    /// The spelling context: a module id (its TU), `CTX_INST | owner` (owner's instance shard)
    /// or -1 (package-level text with no TU of its own).
    pub(package) mark_ctx: i64,
    /// The impl fn `method_by_name` last resolved (node NONE when none): callers that must
    /// demand the instance body read it back (the return carries only the spelling).
    pub(package) last_method_def: DefId,
    /// When set, every successful instance spelling records once (descriptor + the active subs
    /// env) so TU assembly can define aggregates the planner's closure never reached.
    pub(package) agg_on: bool,
    pub(package) agg_reqs: Vector<AggReq>,
    agg_seen: Map<u64, u64>,
    /// Frontier shard capture of instance-aggregate claims (1:1 with agg_reqs pushes).
    pub(package) sh_on: bool,
    pub(package) sh_agg_k: Vector<u64>,
    // The emission's master (`new_like` of a prepared one, `prepare_shared`), whose package tables this
    // mangler reads: `own_idx` and the extend rows, complete before the shards start and written no
    // more. Null: this mangler builds its own.
    base: *const Mangler,
    shared: bool, // `prepare_shared` built this mangler's package tables
    // Per module, fnode -> owning extend/interface, built on first query: symbol resolution asks
    // per CALL SITE, so membership must be a lookup, not a rescan of the module's item list.
    own_built: Vector<bool>,
    own_idx: Map<u64, u64>, // (module << 32 | fnode) -> (extend << 32 | interface)
    // Per module, owner -> its first `@export`/`@import` attribute index, built on first query for
    // the same reason: `sym_override` runs per symbol spelling.
    pin_built: Vector<bool>,
    pin_idx: Map<u64, u64>, // (module << 32 | owner) -> attribute index
    ovl_memo: Map<u64, u64>, // overload_count keyed by (cur, tmod, tdecl, name) hash
    // method_by_name misses keyed by (receiver decl or builtin, name) hash: callers probe for methods
    // that often do not exist (`free`, `eq`, `cmp`), and a miss reads every extend of the receiver.
    miss_memo: Set<u64>,
    // `conform_ext` answers for extends that apply to every instance: (decl, interface) key ->
    // module << 32 | extend node.
    conf_memo: Map<u64, u64>,
    // free_method answers keyed by declaration: every drop asks, and an answer scans the items.
    free_memo: Map<u64, u64>,
    // The package's extends by target declaration (`ext_target`), built on the first `find_method`:
    // `ext_rows` holds module << 32 | extend node in module order, then item order, `ext_head` maps
    // a target to its first row and `ext_next` chains each row to the next one of its target.
    ext_built: bool,
    ext_rows: Vector<u64>,
    ext_head: Map<u64, u32>,
    ext_next: Vector<u32>,
    last_edge: u64, // the spelling edge recorded last: spellings cluster, so most repeat it
    /// While on, spellings record no edge: the caller reads the text but the output never
    /// spells it (identifier reservation).
    pub(package) no_edges: bool,
    /// Per-TU emission journal (driver/tuc): while on, every cross-TU-gated attempt the emitter
    /// makes is logged pre-dedup, so a later build can replay a module's side effects through the
    /// SAME gates without lowering its bodies. Off during replay and outside the seed loop.
    pub(package) rec_on: bool,
    /// While recording, the hash of each method name a lookup over every module's extends asked for
    /// (`find_method`): the section keeps them with what defines each (`driver::tuc::Tuc::sec_rec`).
    pub(package) mlog: Vector<u64>,
    pub(package) rec: Vector<RecEv>,
    /// The concrete functions the seed pass emits, as `module << 32 | node` (null: every one, and
    /// `fn_ref` records nothing). A function the text spells outside it joins `fn_dem` once, in
    /// spelling order, and the driver emits it late.
    pub(package) fn_pred: *const Set<u64>,
    pub(package) fn_seen: Set<u64>,
    pub(package) fn_dem: Vector<DefId>,
    /// Attempts already journaled, keyed (gate key, mark_ctx): a dup attempt must be replayable
    /// once per module (its first claimant may vanish), and never more.
    pub(package) rec_dups: Set<u64>,
    /// Target layout service for ZST decisions (`is_zst`): storage elision is a pure function of
    /// final layout, never of syntax, so both manglers (TU and body emitters) answer identically.
    pub(package) lay: lay::Svc,
    /// Substitution-free classification memo keyed (module << 32 | type): bit0 computed, bit1
    /// zero-sized, bit2 unit/never. One resolve+layout then serves every emission gate probe.
    zmemo: Map<u64, u64>,
    zenv: Vector<lay::LayoutEnv>, // layout_at scratch: one frame per visible binding
    lib_names: arc::Arc<Set<str<'static>>>, // C_LIB_NAMES, indexed (one set for an emission's shards)
    // Direct-mapped cache of `ident` escape verdicts, one module << 48 | span start << 16 | length
    // << 1 | escaped per slot: a name spells about 6 times, mostly close together, and the keyword
    // and macro tests cost more than the probe.
    esc_seen: Vector<u64>,
    // Precomputed module symbol prefixes (`short_table` / `share_short`): flat byte buffer + offsets.
    pfx_own: String,
    pfx_off_own: Vector<u32>,
    pfx_bytes: *const u8,
    pfx_at: *const u32,
    // Reusable scratch and top-level memo for `reaches_dyn`.
    dyn_seen: Set<u64>,
    dyn_memo: Map<u64, bool>,
}

/// Spell item `d`'s C name, `out[st..]`, as its alias when its extern block's header is scoped
/// (`Package::extern_item_scoped`): `x_token` of the name. The header's generated file defines the
/// alias as the name (`driver::emit::cemit_extern_includes`), and since no other C name spells the
/// token, exactly the files that use one of the header's items include that file.
pub(package) fn x_alias(p: &loader::Package, d: DefId, out: &mut String, st: usize) {
    if !p.extern_item_scoped(d) {
        return;
    }
    let nm = String::from_str(out.as_str().slice(st, out.len()));
    out.truncate(st);
    x_token(&nm, out);
}

/// The alias token of C spelling `name` of an extern item (`x_alias`): `__sc_x_` and the spelling,
/// a space as `_` (`struct stat` is `__sc_x_struct_stat`, apart from function `stat`).
pub(package) fn x_token(name: str, out: &mut String) {
    out.push_str("__sc_x_");
    for i in 0..name.len() {
        out.push_byte(
            if name[i] == b' ' {
                b'_'
            } else {
                name[i]
            },
        );
    }
}

// RecEv kinds; the payload schema per kind is fixed by its recording site.
/// Journaled event kinds (RecEv.kind); the trailing phrases say which fields each kind uses.
pub(package) const RK_CHUNK: u8 = 1; // s1 = TU chunk text (driver-recorded, replay re-derives the proto)
pub(package) const RK_ENV: u8 = 2; // h = env name hash, s1 = env struct body
pub(package) const RK_AUX: u8 = 3; // s1 = `_ret` typedef slice
pub(package) const RK_EFWD: u8 = 4; // s1 = env forward-typedef slice
pub(package) const RK_EDEF: u8 = 5; // h = env hash defined by this module (env_skip/env_hashes mark)
pub(package) const RK_DEMAND: u8 = 6; // b/c = def, s1 = sym, s2 = sfx, subs; h = demand_seen key (0 = ungated)
pub(package) const RK_GLUE: u8 = 7; // h = gate, a = em, d = ty, s1 = sym, subs = recorded env
pub(package) const RK_STAT: u8 = 8; // h = gate, a = em, b/c = def, d = ty, s1 = sym
pub(package) const RK_EXT: u8 = 9; // h = gate, s1 = extern prototype line
pub(package) const RK_DYNREQ: u8 = 10; // a = pm, b = t (cem.dyn_request call)
pub(package) const RK_DYNTAB: u8 = 11; // a = pm, b = dyn t, c = srm, d = srt, h = own flag, subs[0] = allocator (dyn_pair call)
pub(package) const RK_TI: u8 = 12; // a = rm, b = rt (type_info descriptor request)
pub(package) const RK_BLK: u8 = 13; // a/b = blocking callee DefId (blk_wrapper call)
pub(package) const RK_AGG: u8 = 14; // h = gate, a = pm, b/c/d+xs = TyInstance, subs = spelling env
pub(package) const RK_MDYN: u8 = 15; // a = pm, b = t (mangler dyn_reqs entry)
pub(package) const RK_EDGE: u8 = 16; // xs = spelling row of this module, bit 15 = type edge (driver-recorded)
pub(package) const RK_MAIN: u8 = 17; // a = main_argv (driver-recorded, module holds `main`)
pub(package) const RK_ZST: u8 = 18; // a = alignment (ZST sentinel demand)
pub(package) const RK_HEDGE: u8 = 19; // a = owner module, h = definition key of the embedded type (header edge)
pub(package) const RK_TNEED: u8 = 20; // xs = type-need keys of this module's row as (low, high) word pairs (driver-recorded)
pub(package) const RK_WRAP: u8 = 21; // h = wrapper name hash, s1 = element C name, s2 = wrapper definition
pub(package) const RK_PACK: u8 = 22; // h = result pack name hash, s1 = its C name, s2 = its definition
pub(package) const RK_FNREF: u8 = 23; // a/b = a concrete function the module's text spells (`fn_ref`)
// The slot count of `Mangler.esc_seen` (`>> 52` of a 64-bit hash picks one).
const ESC_SLOTS: usize = 4096;
// The end of an `ext_next` chain.
const EXT_END: u32 = 0xFFFFFFFFu32;
/// `mark_ctx` of owner module `o`'s instance shard: `CTX_INST | o`.
pub(package) const CTX_INST: i64 = 0x10000;

// FNV-1a of the bytes hashed into `h` followed by `s` (`fnv_more(fnv(x), s) == fnv((x + s))`).
const fn fnv_more(h: u64, s: str) u64 {
    let mut x = h;
    for k in 0..s.len() {
        x = (x ^ s.byte_at(k) as u64).wrapping_mul(0x100000001b3u64);
    }
    return x;
}

/// One journaled emission side effect. Fields are kind-specific (see RK_*); unused ones stay zero.
pub(package) struct RecEv {
    pub(package) kind: u8,
    pub(package) a: u32,
    pub(package) b: u32,
    pub(package) c: u32,
    pub(package) d: u32,
    pub(package) h: u64,
    pub(package) s1: String,
    pub(package) s2: String,
    pub(package) subs: Vector<MSub>,
    pub(package) xs: Vector<u32>,
}

extend RecEv {
    /// An event of `kind` with every field zero or empty.
    pub(package) const fn blank(kind: u8) RecEv {
        return RecEv { kind: kind };
    }
}

/// One recorded instance spelling: replaying `it` under `subs` re-derives the same C name.
pub(package) struct AggReq {
    pub(package) pm: ModuleId,
    pub(package) it: TyInstance,
    pub(package) subs: Vector<MSub>,
}

/// One dyn spelling site: the pool the TYPE_DYN lives in.
pub(package) struct DynReq {
    pub(package) pm: ModuleId,
    pub(package) t: TypeId,
}

/// The wrapper struct of a pointee array of aggregates (`Mangler::ptr_wraps`): `name` (FNV `h`),
/// the C name of its innermost element `elem`, and its definition `body` (the struct and its
/// layout check).
pub(package) struct WrapReq {
    pub(package) h: u64,
    pub(package) elem: String,
    pub(package) body: String,
}

/// One substitution binding: param decl `(pm, pnode)` resolves to pool type `(am, at)`. `lim` is
/// the stack size when the binding's GROUP was pushed: the payload references that env, so its
/// resolution never consults this frame or its siblings (a param bound to a derived spelling of
/// itself substitutes exactly once).
pub(package) struct MSub {
    pub(package) pnode: NodeId,
    pub(package) at: TypeId,
    pub(package) lim: u32,
    pub(package) pm: ModuleId,
    pub(package) am: ModuleId,
}

/// A copy of the substitution chain `v`.
pub(package) fn subs_copy(v: &Vector<MSub>) Vector<MSub> {
    // `reserve` (not an exact capacity) keeps the 8-slot growth minimum: the binds a snapshot
    // usually gets next fit without a second allocation.
    let mut out = Vector::<MSub>::new();
    out.reserve(v.len());
    for i in 0..v.len() {
        out.push(*v.at(i));
    }
    return out;
}

extend Mangler {
    /// A mangler over `pkg` (which must outlive it); prefixing is on iff the package holds more than
    /// one program module besides the runtime.
    pub(package) fn new(pkg: *const loader::Package) Mangler {
        let p = unsafe &*pkg;
        let mut user_mods: usize = 0;
        for i in 0..p.modules.len() {
            if !p.modules.at(i).prelude && !p.is_rt(i as i32) && !p.prelude_dep(i) {
                user_mods += 1;
            }
        }
        let mut lib_names = Set::<str<'static>>::new();
        let mut w: usize = 0;
        for i in 0..C_LIB_NAMES.len() + 1 {
            if i == C_LIB_NAMES.len() || C_LIB_NAMES.byte_at(i) == b' ' || C_LIB_NAMES.byte_at(i) == b'\n' {
                if i > w {
                    lib_names.insert(C_LIB_NAMES.slice(w, i));
                }
                w = i + 1;
            }
        }
        return Mangler::make(
            pkg,
            user_mods > 1,
            p.prelude_lookup("Global", true),
            p.prelude_lookup("Box", true),
            lay::niche_decls(p),
            arc::Arc::<Set<str<'static>>>::new(lib_names),
        );
    }

    /// A mangler as `new` makes for `proto`'s package, the package's constants taken from `proto`.
    pub(package) fn new_like(proto: &Mangler) Mangler {
        let mut m = Mangler::make(
            proto.pkg,
            proto.mangle,
            loader::LookupHit { node: proto.ph_global.node, mid: proto.ph_global.mid },
            loader::LookupHit { node: proto.ph_box.node, mid: proto.ph_box.mid },
            proto.nd,
            proto.lib_names.clone(),
        );
        m.base = pick::<*const Mangler>(proto.shared, proto, proto.base);
        return m;
    }

    /// Exchange the identifier escape cache (`ident`) with `v`: a pooled one serves the shards in turn, its
    /// verdicts depending on the package alone.
    pub(package) fn swap_escapes(self: &mut Self, v: &mut Vector<u64>) {
        let mine = replace(&mut self.esc_seen, Vector::<u64>::new());
        self.esc_seen = replace(v, mine);
    }

    /// Exchange the type layout cache (`lay`) with `s`: a pooled one serves the shards in turn, its
    /// layout results depending on the package alone.
    pub(package) fn swap_layout(self: &mut Self, s: &mut lay::Svc) {
        let mine = replace(&mut self.lay, lay::Svc::new(self.pkg));
        self.lay = replace(s, mine);
    }

    /// Build the package tables (`own_idx`, the extend rows) whole, for the manglers `new_like` makes of
    /// this one to read (`base`) instead of each building its own: every one depends on the package alone.
    pub(package) fn prepare_shared(self: &mut Self) {
        for m in 0..self.p().modules.len() {
            if self.p().modules.at(m).has_ast {
                self.own_build(m as ModuleId);
            }
        }
        self.ext_build();
        self.shared = true;
    }

    fn make(
        pkg: *const loader::Package,
        mangle: bool,
        ph_global: loader::LookupHit,
        ph_box: loader::LookupHit,
        nd: lay::NicheDecls,
        lib_names: arc::Arc<Set<str<'static>>>,
    ) Mangler {
        return Mangler {
            pkg: pkg,
            mangle: mangle,
            ph_global: ph_global,
            ph_box: ph_box,
            secret: secret_decl(unsafe &*pkg),
            nd: nd,
            subs_gen: 1,
            vec_regs: simd_enabled(unsafe &*pkg),
            vec_reg_bytes: vec_reg_bytes(unsafe (*pkg).features),
            mark_ctx: -1,
            last_method_def: DefId { module: 0, node: NODE_NONE },
            last_edge: 0xFFFFFFFFFFFFFFFFu64,
            lay: lay::Svc::new(pkg),
            lib_names: lib_names,
        };
    }

    // The packed owner record of `fnode` (module `m`): extend node in the high half, interface
    // node in the low half, zero halves = not a member.
    fn owner_of(self: &mut Self, m: ModuleId, fnode: NodeId) u64 {
        let t = if self.base != null {
            self.base
        } else {
            self.own_build(m);
            self as *const Mangler
        };
        return switch unsafe (*t).own_idx.get(&skey_mix(0, m as u64 << 32 | fnode as u64)) {
            Some(v) => *v,
            None => 0u64,
        };
    }

    // `own_idx`'s entries of module `m`, once.
    fn own_build(self: &mut Self, m: ModuleId) {
        if self.own_built.len() == 0 {
            self.own_built.resize_default(self.p().modules.len());
        }
        if !self.own_built[m as usize] {
            self.own_built.set(m as usize, true);
            let a = self.p().module_ast_const(m);
            let items = unsafe (*a).at_const((*a).root).as_data.program.items;
            for i in 0..items.len {
                let iid = unsafe (*a).list(items)[i as usize];
                let k = unsafe (*a).at_const(iid).kind;
                if k == NodeKind::NODE_EXTEND {
                    let ms = unsafe (*a).ext(iid).extend_def.items;
                    for j in 0..ms.len {
                        let mid = unsafe (*a).list(ms)[j as usize];
                        self.own_idx.insert(skey_mix(0, m as u64 << 32 | mid as u64), iid as u64 << 32);
                    }
                } else if k == NodeKind::NODE_INTERFACE {
                    let ms = unsafe (*a).ext(iid).interface_def.items;
                    for j in 0..ms.len {
                        let mid = unsafe (*a).list(ms)[j as usize];
                        self.own_idx.insert(skey_mix(0, m as u64 << 32 | mid as u64), iid);
                    }
                }
            }
        }
    }

    const fn p<'a>(self: &Self) &'a loader::Package {
        return unsafe &*self.pkg;
    }

    /// The generation of the bindings in place: it changes whenever they do (`subs`), so a result of
    /// the bindings stays valid while it is the same.
    pub(package) const fn subs_gen(self: &Self) u64 {
        return self.subs_gen;
    }

    /// Bind a generic param for per-instance spelling; pop with `pop_subs` (LIFO frames).
    pub(package) fn push_sub(self: &mut Self, pm: ModuleId, pnode: NodeId, am: ModuleId, at: TypeId) {
        let lim = self.subs.len() as u32;
        self.subs.push(MSub { pm: pm, pnode: pnode, am: am, at: at, lim: lim });
        self.subs_gen += 1;
    }
    /// Bind generics `gens` (declared in module `pm`) to the args of `it` (spelled in module `am`), up to
    /// the shorter of the two lists. Returns the binding count for pop_subs.
    pub(package) fn push_generics(self: &mut Self, pm: ModuleId, gens: NodeList, am: ModuleId, it: &TyInstance) usize {
        let a = self.p().module_ast_const(pm);
        let mut n: u32 = 0;
        while n < gens.len && n as u8 < it.n {
            self.push_sub(pm, unsafe (*a).list(gens)[n as usize], am, unsafe it.args[n as usize]);
            n += 1;
        }
        return n as usize;
    }
    /// Bind a parameterized closure's enclosing generic parameters to its `FN_INST` arguments.
    /// Returns the binding count for `pop_subs` (0 when `y` is not `FN_INST`).
    pub(package) fn push_closure_subs(self: &mut Self, am: ModuleId, y: &Ty) usize {
        if !y.fn_inst() {
            return 0;
        }
        let it = *unsafe (*self.p().module_ast_const(am)).instance(y.as_data.fnp.sig);
        let mut pbuf: [NodeId; 8] = [[0] = NODE_NONE];
        let np = unsafe (*self.p().module_ast_const(it.module)).fn_enclosing_generics(it.decl, &mut pbuf[0]);
        let lim = self.subs.len() as u32;
        let mut n: u32 = 0;
        while n < np && n < it.n as u32 {
            self.subs.push(
                MSub { pm: it.module, pnode: pbuf[n as usize], am: am, at: unsafe it.args[n as usize], lim: lim },
            );
            n += 1;
        }
        if n != 0 {
            self.subs_gen += 1;
        }
        return n as usize;
    }
    /// Re-push a recorded binding, keeping its env boundary (demand chains rebuild from index 0).
    pub(package) fn push_msub(self: &mut Self, sb: MSub) {
        self.subs.push(sb);
        self.subs_gen += 1;
    }
    /// Pop the `n` most recent bindings. Panics: fewer than `n` bindings are active.
    pub(package) fn pop_subs(self: &mut Self, n: usize) {
        self.subs.truncate(self.subs.len() - n);
        self.subs_gen += 1;
    }
    /// One bit per binding of demand chain `chain` (first binding highest, above a leading 1): whether
    /// its payload is zero-sized, resolved through the bindings below its env (`MSub.lim`). A payload
    /// that names a caller's parameter (`T := V`) takes the bit of that parameter's binding.
    pub(package) fn chain_zst_bits(self: &mut Self, chain: &Vector<MSub>) u64 {
        let outer = replace(&mut self.subs, Vector::<MSub>::with_capacity(chain.len()));
        let mut zb: u64 = 1;
        for i in 0..chain.len() {
            let sb = *chain.at(i);
            self.subs.truncate(0);
            for k in 0..(sb.lim as usize).min(i) {
                self.subs.push(*chain.at(k));
            }
            self.subs_gen += 1;
            zb = zb << 1 | self.is_zst(sb.am, sb.at) as u64;
        }
        self.subs = outer;
        self.subs_gen += 1;
        return zb;
    }
    /// Drop every binding.
    pub(package) fn clear_subs(self: &mut Self) {
        self.subs.truncate(0);
        self.subs_gen += 1;
    }

    /// Fold a canonical const-generic expression under the substitution stack: every referenced
    /// parameter must bind to a TYPE_CONST. The value's two's complement bits land in `out_val`, its
    /// integer type in `bt`. False when a parameter is unbound or non-const.
    pub(package) fn fold_cexpr(self: &Self, pm: ModuleId, t: TypeId, out_val: &mut i64, bt: &mut BuiltinType) bool {
        return self.fold_cexpr_d(pm, t, out_val, bt, 0, self.subs.len());
    }
    /// Ground any const-valued payload (TYPE_CONST, expression, or bound param) below `lim`: its bits
    /// and integer type, as `fold_cexpr`.
    pub(package) fn fold_cval_at(
        self: &Self,
        am: ModuleId,
        at: TypeId,
        out_val: &mut i64,
        bt: &mut BuiltinType,
        lim: usize,
    ) bool {
        let l = lim.min(self.subs.len());
        let y = *unsafe (*self.p().module_ast_const(am)).type_at(at);
        if y.kind == TypeKind::TYPE_CONST {
            *out_val = y.as_data.value;
            *bt = y.cbt();
            return true;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            return self.fold_cexpr_d(am, at, out_val, bt, 0, l);
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            return self.fold_generic_d(&y, out_val, bt, 0, l);
        }
        return false;
    }

    // Ground a const-bound GENERIC param to its value (bits and integer type): frames innermost-first,
    // each matched frame's payload folding strictly below that frame's env boundary.
    fn fold_generic_d(self: &Self, y: &Ty, out_val: &mut i64, bt: &mut BuiltinType, depth: u32, lim: usize) bool {
        if depth > 8 {
            return false;
        }
        let mut k = lim;
        while k > 0 {
            k -= 1;
            let sb = *self.subs.at(k);
            if sb.pm != y.module || sb.pnode != y.as_data.decl {
                continue;
            }
            let kl = (sb.lim as usize).min(k);
            let by = *unsafe (*self.p().module_ast_const(sb.am)).type_at(sb.at);
            if by.kind == TypeKind::TYPE_CONST {
                *out_val = by.as_data.value;
                *bt = by.cbt();
                return true;
            }
            if by.kind == TypeKind::TYPE_CONST_EXPR {
                if self.fold_cexpr_d(sb.am, sb.at, out_val, bt, depth + 1, kl) {
                    return true;
                }
            } else if by.kind == TypeKind::TYPE_GENERIC {
                if self.fold_generic_d(&by, out_val, bt, depth + 1, kl) {
                    return true;
                }
            }
        }
        return false;
    }

    fn fold_cexpr_d(
        self: &Self,
        pm: ModuleId,
        t: TypeId,
        out_val: &mut i64,
        bt: &mut BuiltinType,
        depth: u32,
        lim: usize,
    ) bool {
        if depth > 8 {
            return false;
        }
        let a = self.p().module_ast_const(pm);
        let y = *unsafe (*a).type_at(t);
        let l = *unsafe (*a).const_lin_at(y.as_data.inst);
        let mut v = l.k;
        for i in 0..l.n {
            let c = unsafe l.c[i as usize];
            if c.is_zero() {
                continue;
            }
            let pd = unsafe l.p[i as usize];
            // Bindings try innermost-first with backtracking, but a frame's payload resolves only
            // through frames BELOW it (its env when pushed); a width bound to a derived
            // expression of itself must apply exactly once, grounding in the outer value.
            let mut bv: i64 = 0;
            let mut bb = BuiltinType::BT_COUNT;
            let mut got = false;
            let mut k = lim;
            while k > 0 && !got {
                k -= 1;
                let sb = *self.subs.at(k);
                if sb.pm != pd.module || sb.pnode != pd.node {
                    continue;
                }
                let kl = (sb.lim as usize).min(k);
                let mut rm = sb.am;
                let mut rt = sb.at;
                let mut env: usize = 0;
                if !self.resolve_from(sb.am, sb.at, &mut rm, &mut rt, 0, kl, &mut env) {
                    continue;
                }
                let by = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
                if by.kind == TypeKind::TYPE_CONST {
                    bv = by.as_data.value;
                    bb = by.cbt();
                    got = true;
                } else if by.kind == TypeKind::TYPE_CONST_EXPR {
                    if self.fold_cexpr_d(rm, rt, &mut bv, &mut bb, depth + 1, kl) {
                        got = true;
                    }
                }
            }
            if !got {
                // A term naming a module CONST (not a generic param): the evaluator has its value.
                let pa = self.p().module_ast_const(pd.module);
                if unsafe (*pa).at_const(pd.node).kind == NodeKind::NODE_CONST && self.p().cir != null {
                    let cev = unsafe &mut *(self.p().cir as *mut iri::Interp);
                    let cv = cev.eval(pd.module, unsafe (*pa).at_const(pd.node).as_data.const_def.value);
                    if cv.kind == iri::IV_INT && lin_acc(&mut v, c, iri::iv_exact(&cv)) {
                        continue;
                    }
                }
                return false;
            }
            if !lin_acc(&mut v, c, cval_exact(bv, bb)) {
                return false;
            }
        }
        let mut r = i128::zero();
        if !l.finish(v, lay::target_for(self.p().arch).ptr == 4, &mut r) {
            return false;
        }
        *out_val = cval_bits(r);
        *bt = l.to;
        return true;
    }

    /// Innermost-wins resolution of `(pm, t)` through the substitution stack: TYPE_GENERIC hops to
    /// its binding's pool; anything else stays put. Returns false when an unbound param remains.
    pub(package) fn resolve(self: &Self, pm: ModuleId, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) bool {
        let mut env: usize = 0;
        return self.resolve_from(pm, t, rm, rt, 0, self.subs.len(), &mut env);
    }

    /// `resolve`, also giving the stack size `env` the result's own params resolve under: a
    /// binding's payload references the env it was pushed in, never its own frame or later ones.
    pub(package) fn resolve_env(
        self: &Self,
        pm: ModuleId,
        t: TypeId,
        rm: &mut ModuleId,
        rt: &mut TypeId,
        env: &mut usize,
    ) bool {
        return self.resolve_from(pm, t, rm, rt, 0, self.subs.len(), env);
    }

    /// Lift the frames from `env` up off the stack while the resolved payload `(rm, rt)` is read, so
    /// a param bound to a derived spelling of itself (`T := W<T>`) substitutes once instead of
    /// forever. A concrete payload names no param and moves nothing. Returns the mark `unhide` takes.
    pub(package) fn hide_from(self: &mut Self, env: usize, rm: ModuleId, rt: TypeId) usize {
        let h0 = self.hidden.len();
        if env < self.subs.len() && !unsafe (*self.p().module_ast_const(rm)).type_concrete(rt) {
            for i in env..self.subs.len() {
                self.hidden.push(*self.subs.at(i));
            }
            self.subs.truncate(env);
            self.subs_gen += 1;
        }
        return h0;
    }

    /// Restore the frames `hide_from` lifted at mark `h0`.
    pub(package) fn unhide(self: &mut Self, h0: usize) {
        for i in h0..self.hidden.len() {
            self.subs.push(*self.hidden.at(i));
        }
        if h0 < self.hidden.len() {
            self.subs_gen += 1;
        }
        self.hidden.truncate(h0);
    }

    /// `(pm, t)` with every generic parameter substituted through the stack, as a concrete type
    /// interned into pool `dm`. False when a parameter stays unbound, or for a type shape a value
    /// never names (a field projection over parameters).
    pub(package) fn ground(self: &mut Self, pm: ModuleId, t: TypeId, dm: ModuleId, out: &mut TypeId) bool {
        return self.ground_l(pm, t, dm, self.subs.len(), out, 0);
    }

    /// `ground` reading only the frames below `lim`. An associated type (`T::Output`) grounds to its
    /// conformance's type (`Package::assoc_norm`).
    pub(package) fn ground_l(
        self: &Self,
        pm: ModuleId,
        t: TypeId,
        dm: ModuleId,
        lim: usize,
        out: &mut TypeId,
        depth: u32,
    ) bool {
        if depth > 16 {
            return false;
        }
        let pa = self.p().module_ast_const(pm);
        let da = self.p().module_ast_ptr(dm);
        let y = *unsafe (*pa).type_at(t);
        if unsafe (*pa).type_concrete(t) {
            let mut r0 = unsafe (*da).reintern(unsafe &*pa, t);
            if self.p().has_gen_syntax {
                let gm0 = self.p().gen_ty_of(r0);
                if gm0 != TYPE_NONE {
                    r0 = gm0;
                }
            }
            *out = r0;
            return true;
        }
        if y.has_pat() {
            // A pattern type: its base, then its pattern's bounds (`usize is 0..N`), an exclusive bound
            // made constant inclusive, as the checker's substitution leaves it.
            let mut by = y;
            by.qualifier = by.qualifier & ~TQ_PAT;
            by.as_data.pat.slot = TYPE_NONE;
            let mut b = TYPE_NONE;
            if !self.ground_ty(pm, TYPE_NONE, by, dm, lim, &mut b, depth) {
                return false;
            }
            let p = *unsafe (*pa).type_at(y.pat());
            let mut np = p;
            for k in 0..2 {
                let bt = pick(k == 0, p.as_data.arr.elem, p.as_data.arr.len);
                let mut g = TYPE_NONE;
                if bt != TYPE_NONE && !self.ground_l(pm, bt, dm, lim, &mut g, depth + 1) {
                    return false;
                }
                if k == 0 {
                    np.as_data.arr.elem = g;
                } else {
                    np.as_data.arr.len = g;
                }
            }
            if np.as_data.arr.len != TYPE_NONE {
                let hy = *unsafe (*da).type_at(np.as_data.arr.len);
                if let Some(v) = pat_hi_incl(&np, &hy, lay::target_for(self.p().arch).ptr == 4) {
                    np.as_data.arr.len = unsafe (*da).const_value(cval_bits(v), hy.cbt());
                    np.qualifier = np.qualifier & ~PK_HI_EXCL;
                }
            }
            let pt = unsafe (*da).intern_type(np);
            *out = unsafe (*da).with_pat(b, pt);
            return true;
        }
        return self.ground_ty(pm, t, y, dm, lim, out, depth);
    }

    // `ground_l` of type `y` of pool `pm`, the record at `t` (TYPE_NONE for a record no id names: a
    // pattern type's base), not concrete unless `t` is TYPE_NONE.
    fn ground_ty(self: &Self, pm: ModuleId, t: TypeId, y: Ty, dm: ModuleId, lim: usize, out: &mut TypeId, depth: u32) bool {
        let pa = self.p().module_ast_const(pm);
        let da = self.p().module_ast_ptr(dm);
        if t == TYPE_NONE && (y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_ENUM) {
            *out = unsafe (*da).intern_type(y);
            return true;
        }
        let mut cv: i64 = 0;
        let mut bt = BuiltinType::BT_COUNT;
        if y.kind == TypeKind::TYPE_GENERIC && self.fold_generic_d(&y, &mut cv, &mut bt, 0, lim) || y.kind == TypeKind::TYPE_CONST_EXPR && self.fold_cexpr_d(
            pm,
            t,
            &mut cv,
            &mut bt,
            0,
            lim,
        ) {
            *out = unsafe (*da).const_value(cv, bt);
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            let mut env: usize = 0;
            if !self.resolve_from(pm, t, &mut rm, &mut rt, 0, lim, &mut env) {
                return false;
            }
            return self.ground_l(rm, rt, dm, env, out, depth + 1);
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_SLICE || y.arr_like() {
            let mut e = TYPE_NONE;
            if !self.ground_l(pm, y.as_data.elem, dm, lim, &mut e, depth + 1) {
                return false;
            }
            if y.arr_sym() {
                let mut lt = TYPE_NONE;
                if !self.ground_l(pm, y.as_data.arr.len, dm, lim, &mut lt, depth + 1) {
                    return false;
                }
                *out = unsafe (*da).intern_array(y.kind, e, lt);
                return true;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            *out = unsafe (*da).intern_type(nt);
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_DYN || y.fn_sig() || y.fn_inst() {
            let mut it = *unsafe (*pa).instance(y.rec());
            if y.kind == TypeKind::TYPE_DYN && it.decl == NODE_NONE {
                return false; // a `dyn fn` over parameters
            }
            for i in 0..it.n {
                let mut g = TYPE_NONE;
                if !self.ground_l(pm, unsafe it.args[i as usize], dm, lim, &mut g, depth + 1) {
                    return false;
                }
                unsafe it.args[i as usize] = g;
            }
            if y.kind == TypeKind::TYPE_ASSOC {
                return self.p().assoc_norm(dm, &it, out, depth + 1);
            }
            *out = if y.fn_sig() {
                unsafe (*da).intern_sig_rec(&it, y.qualifier)
            } else if y.fn_inst() {
                unsafe (*da).intern_closure_inst(y.module, y.as_data.fnp.decl, it.decl, &it.args[0], it.n)
            } else if y.kind == TypeKind::TYPE_DYN {
                unsafe (*da).intern_dyn(it.module, it.decl, &it.args[0], it.n, y.qualifier)
            } else {
                let r0 = unsafe (*da).intern_instance(it.module, it.decl, &it.args[0], it.n);
                if self.p().has_gen_syntax {
                    let gm0 = self.p().gen_ty_of(r0);
                    pick(gm0 != TYPE_NONE, gm0, r0)
                } else {
                    r0
                }
            };
            return true;
        }
        return false;
    }

    /// Substitution-free-memoized classification behind `is_zst`/`erased`: one resolve + one
    /// (cached) layout query per (module, type). Instance emission (subs active) bypasses the memo:
    /// the same pool TypeId legitimately resolves differently per instantiation.
    pub(package) fn zclass(self: &mut Self, pm: ModuleId, t: TypeId) u64 {
        let memoable = self.subs.len() == 0;
        // Mixed key: the map hashes u64 identically, and unmixed (module << 32 | type) keys
        // collide across modules in the masked low bits (probe chains grow with module count).
        let key = skey_mix(0, pm as u64 << 32 | t as u64);
        if memoable {
            switch self.zmemo.get(&key) {
                Some(v) => {
                    return *v;
                },
                None => {},
            }
        }
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        let bound = self.resolve_env(pm, t, &mut rm, &mut rt, &mut env);
        if !bound {
            rm = pm;
            rt = t;
        }
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        let mut v: u64 = 1;
        if y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_BUILTIN && unsafe y.as_data.builtin == BuiltinType::BT_VOID {
            v = v | 4;
        } else if bound && y.kind != TypeKind::TYPE_BUILTIN && y.kind != TypeKind::TYPE_POINTER && y.kind != TypeKind::TYPE_REFERENCE && y.kind != TypeKind::TYPE_FUNCTION && y.kind != TypeKind::TYPE_DYN {
            let lo = self.layout_at(rm, rt, env);
            if lo.ok && lo.size == 0 {
                v = v | 2;
            }
        }
        if memoable {
            self.zmemo.insert(key, v);
        }
        return v;
    }

    /// Layout of `(pm, t)` under the substitution stack; not-ok when a parameter stays unbound.
    pub(package) fn layout_sub(self: &mut Self, pm: ModuleId, t: TypeId) lay::Layout {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return lay::Layout { ok: false, unbound: true };
        }
        return self.layout_at(rm, rt, env);
    }

    // Layout of resolved `(rm, rt)` under the bindings below `env`. Each binding becomes one
    // layout frame whose lookup continues at the binding below it and whose payload reads under
    // the frames below its `lim`, the env `resolve_from` reads it in.
    fn layout_at(self: &mut Self, rm: ModuleId, rt: TypeId, env: usize) lay::Layout {
        if env == 0 || unsafe (*self.p().module_ast_const(rm)).type_concrete(rt) {
            return self.lay.layout(rm, rt);
        }
        self.zenv.clear();
        self.zenv.reserve(env);
        for i in 0..env {
            let sb = self.subs.at(i);
            let mut fr = lay::LayoutEnv { pmod: sb.pm, params: &sb.pnode, argm: sb.am, n: 1 };
            fr.args[0] = sb.at;
            self.zenv.push(fr);
        }
        for i in 1..env {
            let below: *const lay::LayoutEnv = self.zenv.at(i - 1);
            self.zenv[i].parent = below;
            let mut l = self.subs.at(i).lim as usize;
            if l > i {
                l = i;
            }
            if l > 0 {
                let pe: *const lay::LayoutEnv = self.zenv.at(l - 1);
                self.zenv[i].penv = pe;
            }
        }
        let head: *const lay::LayoutEnv = self.zenv.at(env - 1);
        let r = self.lay.layout_of(rm, rt, head, 0);
        // The layout frames bind parameters only: a type naming an associated type (`W<T::Output>`)
        // lays out grounded.
        let mut g = TYPE_NONE;
        if !r.ok && self.ground(rm, rt, rm, &mut g) {
            return self.lay.layout(rm, g);
        }
        return r;
    }

    /// Final-layout zero-sized test under the active substitution env (storage elision is a pure
    /// function of layout, never syntax). Scalar and pointer kinds can never be zero-sized, so
    /// only aggregate-shaped types pay for resolution and a (cached) layout query. The answer is
    /// an ABI decision every emission site must agree on: it is deterministic per concrete type,
    /// and unresolvable/unlayoutable types uniformly answer material.
    pub(package) fn is_zst(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        if t == TYPE_NONE || self.macro_on {
            // Macro templates keep unresolved params: no per-instance layout exists.
            return false;
        }
        let k = unsafe (*self.p().module_ast_const(pm)).type_at(t).kind;
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_DYN {
            return false;
        }
        return (self.zclass(pm, t) & 2) != 0;
    }

    /// Fold const-generic param `(pm, pnode)` through its bindings, innermost first, to its value's
    /// bits and integer type; false when no binding grounds it.
    pub(package) fn fold_param(self: &Self, pm: ModuleId, pnode: NodeId, out: &mut i64, bt: &mut BuiltinType) bool {
        let mut k = self.subs.len();
        while k > 0 {
            k -= 1;
            let sb = *self.subs.at(k);
            if sb.pm == pm && sb.pnode == pnode && self.fold_cval_at(sb.am, sb.at, out, bt, (sb.lim as usize).min(k)) {
                return true;
            }
        }
        return false;
    }

    /// The element count of array type `y` (pool `pm`) under the active substitutions: its length,
    /// or its symbolic length folded through the bound const arguments; -1 when that does not fold.
    /// The inclusive bounds of range pattern `p` of pool `pm` under the substitution stack: `pat_range`
    /// with each const parameter bound folded (`usize is 0..N`). False for a variant pattern or a bound
    /// that does not fold.
    pub(package) fn pat_bounds(
        self: &Self,
        pm: ModuleId,
        p: TypeId,
        lo: &mut i128,
        hi: &mut i128,
        has_lo: &mut bool,
        has_hi: &mut bool,
    ) bool {
        let y = *unsafe (*self.p().module_ast_const(pm)).type_at(p);
        if y.kind != TypeKind::TYPE_PATTERN || (y.qualifier & PK_VARIANT) != 0 {
            return false;
        }
        for k in 0..2 {
            let b = pick(k == 0, y.as_data.arr.elem, y.as_data.arr.len);
            let mut v: i64 = 0;
            let mut bt = BuiltinType::BT_COUNT;
            if b != TYPE_NONE && !self.fold_cval_at(pm, b, &mut v, &mut bt, self.subs.len()) {
                return false;
            }
            if k == 0 {
                *has_lo = b != TYPE_NONE;
                *lo = cval_exact(v, bt);
            } else {
                *has_hi = b != TYPE_NONE;
                *hi = cval_exact(v, bt);
                if b != TYPE_NONE && (y.qualifier & PK_HI_EXCL) != 0 {
                    *hi = *hi - i128::one();
                }
            }
        }
        return true;
    }

    // A variant pattern type as an argument (`Option<Shape is Rect { .. }>`): `_v<index>` after its
    // enum, since the pattern may give the instance a niche. A value's own C type (`type_name`'s top
    // level) is its enum's.
    fn variant_segment(self: &Self, pm: ModuleId, y: &Ty, out: &mut String) {
        if y.has_pat() && !(self.own_top && self.seg_depth == 1) {
            let a = unsafe &*self.p().module_ast_const(pm);
            out.push_str("_v");
            out.push_u64(a.type_at(a.type_at(y.pat()).as_data.arr.elem).as_data.value as u64);
        }
    }

    // Range pattern `p` of pool `pm` as a symbol segment (`range_segment`); false when a bound does not fold.
    fn pat_segment(self: &Self, pm: ModuleId, p: TypeId, out: &mut String) bool {
        let (mut lo, mut hi, mut has_lo, mut has_hi) = (i128::zero(), i128::zero(), false, false);
        if !self.pat_bounds(pm, p, &mut lo, &mut hi, &mut has_lo, &mut has_hi) {
            return false;
        }
        range_segment(lo, hi, has_lo, has_hi, out);
        return true;
    }

    // The niche of payload type `t` of `a` (pool `pm`), kind `k` (`lay::niche_kind`), under the
    // substitution stack: a range pattern type's bounds fold there (`pat_bounds`).
    fn niche_sub(self: &Self, pm: ModuleId, a: &Ast, k: u8, t: TypeId) lay::Niche {
        let y = *a.type_at(t);
        if k == lay::NK_NONE && y.has_pat() && (a.type_at(y.pat()).qualifier & PK_VARIANT) != 0 {
            return self.variant_niche(pm, t);
        }
        if y.kind != TypeKind::TYPE_BUILTIN || !y.has_pat() || a.type_concrete(y.pat()) {
            return lay::niche_of(self.p(), a, k, t);
        }
        let (mut lo, mut hi, mut has_lo, mut has_hi) = (i128::zero(), i128::zero(), false, false);
        if !self.pat_bounds(pm, y.pat(), &mut lo, &mut hi, &mut has_lo, &mut has_hi) {
            return lay::NO_NICHE;
        }
        return lay::range_niche(self.p(), unsafe y.as_data.builtin, lo, hi, has_lo, has_hi);
    }

    // The niche of variant pattern type `t` of pool `pm` (`lay::NK_TAG`, `NK_DISC`, `NK_NEST`), as the
    // layout service decides it (`Svc::variant_niche_on`); NO_NICHE when no value is free.
    fn variant_niche(self: &Self, pm: ModuleId, t: TypeId) lay::Niche {
        let a = unsafe &*self.p().module_ast_const(pm);
        let y = *a.type_at(t);
        let v = a.type_at(a.type_at(y.pat()).as_data.arr.elem).as_data.value;
        let mut dm = y.module;
        let mut dn = y.as_data.decl;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        let da = unsafe &*self.p().module_ast_const(dm);
        let mut none: u64 = 0;
        if !da.enum_has_payload(dn) {
            let bytes = (lay::bare_int(self.p(), dm, dn) & ~ENUM_INT_SIGNED) as u32;
            if !lay::variant_none(self.p(), dm, dn, v, bytes, &mut none) {
                return lay::NO_NICHE;
            }
            return lay::Niche { kind: lay::NK_DISC, off: 0, bytes: bytes, none: none };
        }
        let (mut im, mut idn, mut is, mut inn) = (dm, dn, NODE_NONE, NODE_NONE);
        let inner = self.niche_ty(pm, t, &mut im, &mut idn, &mut is, &mut inn);
        if inner.kind != lay::NK_NONE {
            // The pattern's variant is `some`: the word never holds `none`; else it always does.
            let flip: u64 = pick(unsafe da.list(da.ext(dn).aggregate.members)[v as usize] == is, 0u64, 1u64);
            return lay::Niche {
                kind: lay::NK_NEST,
                off: inner.off,
                bytes: inner.bytes,
                none: inner.none ^ flip,
                pm: pm,
                pt: t,
            };
        }
        let bytes = pick(da.enum_tag_is_byte(dn), 1u32, 4u32);
        if !lay::variant_none(self.p(), dm, dn, v, bytes, &mut none) {
            return lay::NO_NICHE;
        }
        return lay::Niche { kind: lay::NK_TAG, off: 0, bytes: bytes, none: none };
    }

    pub(package) fn arr_len(self: &Self, pm: ModuleId, y: &Ty) i64 {
        if !y.arr_sym() {
            return y.as_data.arr.len;
        }
        // A count's bits are its value; anything past u32, negative or above i64::MAX, is no length.
        let mut v: i64 = 0;
        let mut bt = BuiltinType::BT_COUNT;
        if !self.fold_cval_at(pm, y.as_data.arr.len, &mut v, &mut bt, self.subs.len()) || v < 0 || v > 0xFFFFFFFFi64 {
            return -1;
        }
        return v;
    }

    // Innermost-wins WITH BACKTRACKING: merged demand chains can bind one param both to a sibling
    // generic (a cycle that never grounds) and, further out, to the real concrete type; when the
    // innermost route dead-ends, the next-outer binding of the same param is tried. A matched
    // frame's payload resolves only through frames BELOW it (its env when pushed), so a param
    // bound to a derived spelling of itself substitutes exactly once.
    fn resolve_from(
        self: &Self,
        pm: ModuleId,
        t: TypeId,
        rm: &mut ModuleId,
        rt: &mut TypeId,
        guard: u32,
        lim: usize,
        env: &mut usize,
    ) bool {
        let y = *unsafe (*self.p().module_ast_const(pm)).type_at(t);
        if y.kind == TypeKind::TYPE_ASSOC {
            // `T::Output`: the conformance's type, grounded (`assoc_norm`).
            let mut g = TYPE_NONE;
            if !self.ground_l(pm, t, pm, lim, &mut g, 0) {
                return false;
            }
            *rm = pm;
            *rt = g;
            *env = lim;
            return true;
        }
        if self.p().has_gen_syntax && y.kind == TypeKind::TYPE_INSTANCE {
            let it = *unsafe (*self.p().module_ast_const(pm)).instance(y.as_data.inst);
            let da = self.p().module_ast_const(it.module);
            if unsafe (*da).at_const(it.decl).kind == NodeKind::NODE_STRUCT && unsafe (*da).ext(it.decl).aggregate.is_generative {
                let mut g = TYPE_NONE;
                if self.ground_l(pm, t, pm, lim, &mut g, 0) && g != t {
                    *rm = pm;
                    *rt = g;
                    *env = lim;
                    return true;
                }
            }
        }
        if y.kind != TypeKind::TYPE_GENERIC {
            *rm = pm;
            *rt = t;
            *env = lim;
            return true;
        }
        if guard > 16 {
            return false;
        }
        let mut i = lim;
        while i > 0 {
            i -= 1;
            let sb = *self.subs.at(i);
            if sb.pm == y.module && sb.pnode == y.as_data.decl {
                let il = (sb.lim as usize).min(i);
                if self.resolve_from(sb.am, sb.at, rm, rt, guard + 1, il, env) {
                    return true;
                }
            }
        }
        return false;
    }

    /// The prefix verdicts of every module, by module index: bit 0, the module mangles as its basename
    /// alone (no other non-prelude module shares it); bit 1, the first segment of its prefix begins a
    /// prelude symbol (`prelude_stem`: a module `str` beside the prelude's `str__len`), so `modpfx`
    /// follows it with one more `_`. Sorting the basenames settles all of them at once.
    pub(package) fn short_table(self: &mut Self) *const u8 {
        if self.short_ok != null {
            return self.short_ok;
        }
        let p = unsafe &*self.pkg;
        let n = p.modules.len();
        let mut kv = Vector::<BaseIdx>::with_capacity(n);
        for i in 0..n {
            let path = p.modules.at(i).path.as_str();
            kv.push(BaseIdx { key: path.slice(path_base_start(path), path.len()), idx: i as u32 });
        }
        kv.sort_by(base_idx_cmp);
        self.short_own.resize_default(n);
        let mut g: usize = 0;
        while g < n {
            // One group of equal basenames: a member is short when it has a path prefix and no
            // other member is a non-prelude module.
            let mut e = g;
            let mut users: usize = 0;
            while e < n && kv[e].key == kv[g].key {
                users += (!p.modules.at(kv[e].idx as usize).prelude) as usize;
                e += 1;
            }
            for k in g..e {
                let md = p.modules.at(kv[k].idx as usize);
                let others = users - (!md.prelude) as usize;
                let path = md.path.as_str();
                let short = path_base_start(path) != 0 && others == 0;
                let mut esc = false;
                if !md.prelude {
                    let c = path.find("::");
                    let mut seg = path;
                    if short {
                        seg = kv[k].key;
                    } else if c >= 0 {
                        seg = path.slice(0, c as usize);
                    }
                    // A stem: `str_` takes the escape too, so it never spells the escaped `str`.
                    esc = escaped_stem(seg, |w: str| self.prelude_stem(w));
                }
                self.short_own.set(kv[k].idx as usize, short as u8 | esc as u8 << 1);
            }
            g = e;
        }
        self.pfx_own.clear();
        self.pfx_off_own.clear();
        self.pfx_off_own.reserve(n + 1);
        for m in 0..n {
            self.pfx_off_own.push(self.pfx_own.len() as u32);
            let md = p.modules.at(m);
            if md.prelude {
                continue;
            }
            let path = md.path.as_str();
            let plen = path.len();
            let v = self.short_own[m];
            let mut i: usize = if (v & 1) != 0 {
                path_base_start(path)
            } else {
                0
            };
            let mut esc = (v & 2) != 0;
            while i < plen {
                if path.byte_at(i) == b':' && i + 1 < plen && path.byte_at(i + 1) == b':' {
                    if esc {
                        self.pfx_own.push_str("_");
                        esc = false;
                    }
                    self.pfx_own.push_str("__");
                    i += 2;
                } else {
                    self.pfx_own.push_byte(path.byte_at(i));
                    i += 1;
                }
            }
            if esc {
                self.pfx_own.push_str("_");
            }
            self.pfx_own.push_str("__");
        }
        self.pfx_off_own.push(self.pfx_own.len() as u32);
        self.pfx_bytes = self.pfx_own.as_str().ptr();
        self.pfx_at = self.pfx_off_own.as_ptr();
        self.short_ok = self.short_own.as_ptr();
        return self.short_ok;
    }

    /// Take the short-prefix table of `from` (which must outlive this mangler) instead of computing
    /// it again.
    pub(package) fn share_short(self: &mut Self, from: &mut Mangler) {
        self.short_ok = from.short_table();
        self.pfx_bytes = from.pfx_bytes;
        self.pfx_at = from.pfx_at;
    }

    /// Record the cross-TU edge for module `enc` (a module id, bit 15 set when the spelling
    /// was a type name) exactly as spelling it would (replay path for memoized renders and the
    /// per-TU cache).
    pub(package) fn mark_used(self: &mut Self, enc: ModuleId) {
        let m = enc & 0x7FFF;
        let ty = (enc & 0x8000) != 0;
        if m as i64 != self.mark_ctx {
            let src = if self.mark_ctx < 0 {
                65534u64
            } else {
                self.mark_ctx as u64
            };
            let edge = src << 32 | enc as u64;
            if edge != self.last_edge {
                self.last_edge = edge;
                self.um_set(src, m, ty);
            }
        }
    }

    /// The matrix row of spelling context `src`: modules, then the package-level row (65534),
    /// then one row per owner module's instance shard.
    pub(package) const fn um_row(self: &Self, src: u64) usize {
        let n = self.p().modules.len();
        if src == 65534u64 {
            return n;
        }
        if src >= CTX_INST as u64 {
            return n + 1 + (src - CTX_INST as u64) as usize;
        }
        return src as usize;
    }

    /// Words per matrix row.
    pub(package) const fn um_w(self: &Self) usize {
        return (self.p().modules.len() + 63) / 64;
    }

    // The first word of row `r`, which takes zeroed words on first use.
    fn um_take(self: &mut Self, r: usize) usize {
        if self.um_slot.len() == 0 {
            self.um_slot.resize_default(2 * self.p().modules.len() + 1);
        }
        if self.um_slot[r] == 0 {
            let at = self.used_types.len();
            self.um_slot.set(r, at as u32 + 1);
            self.used_types.resize_default(at + self.um_w());
            self.used_syms.resize_default(at + self.um_w());
        }
        return (self.um_slot[r] - 1) as usize;
    }

    // The first word of row `r`; none when the row has no edge.
    const fn um_at(self: &Self, r: usize) Option<usize> {
        if self.um_slot.len() == 0 || self.um_slot[r] == 0 {
            return None;
        }
        return Some((self.um_slot[r] - 1) as usize);
    }

    fn um_set(self: &mut Self, src: u64, dst: ModuleId, ty: bool) {
        if self.p().modules.len() == 0 {
            return;
        }
        let r = self.um_row(src);
        let i = self.um_take(r) + dst as usize / 64;
        let bit = 1u64 << (dst as u64 & 63);
        if ty {
            self.used_types.set(i, self.used_types[i] | bit);
        } else {
            self.used_syms.set(i, self.used_syms[i] | bit);
        }
    }

    /// Frontier merge: absorb shard `o`'s cross-TU row for TU `m` and its instance-aggregate
    /// requests (first module-order claimant wins, matching the serial loop).
    /// The used-mods row is an idempotent OR: absorbed once per shard, outside any demand range.
    pub(package) fn sh_merge_um(self: &mut Self, o: &mut Mangler, m: u64) {
        let r0 = self.um_row(m) as u32;
        self.tn_take(o, r0, r0 + 1);
        self.um_or_row(o, r0 as usize);
    }

    // OR row `r` of shard `o` into this mangler's row `r`.
    fn um_or_row(self: &mut Self, o: &Mangler, r: usize) {
        if let Some(src) = o.um_at(r) {
            let dst = self.um_take(r);
            for k in 0..self.um_w() {
                self.used_types.set(dst + k, self.used_types[dst + k] | o.used_types[src + k]);
                self.used_syms.set(dst + k, self.used_syms[dst + k] | o.used_syms[src + k]);
            }
        }
    }

    // Append shard `o`'s type-need entries of the rows in `[lo, hi)` to this mangler's.
    fn tn_take(self: &mut Self, o: &Mangler, lo: u32, hi: u32) {
        for i in 0..o.tn_key.len() {
            let r = o.tn_row[i];
            if r >= lo && r < hi {
                self.tn_key.push(o.tn_key[i]);
                self.tn_row.push(r);
            }
        }
    }

    /// Frontier merge: absorb every package-level and instance-shard row of shard `o`.
    pub(package) fn sh_merge_inst(self: &mut Self, o: &Mangler) {
        let n0 = self.p().modules.len() as u32;
        self.tn_take(o, n0, 2 * n0 + 1);
        for r in n0 as usize..o.um_slot.len() {
            self.um_or_row(o, r);
        }
    }

    /// Word `k` of context `src`'s row: bit `d` is set when the context spelled a type name (`ty`)
    /// or another symbol owned by module `k * 64 + d`.
    pub(package) const fn um_word(self: &Self, src: u64, k: usize, ty: bool) u64 {
        return switch self.um_at(self.um_row(src)) {
            Some(i) => pick(ty, self.used_types[i + k], self.used_syms[i + k]),
            None => 0u64,
        };
    }

    /// Record in the current context's row that its C text uses the aggregate whose C name has
    /// FNV `h`: complete (`def`) or through a pointer only (see `tn_key`).
    pub(package) fn need_name(self: &mut Self, h: u64, def: bool) {
        if !self.tn_on || self.no_edges {
            return;
        }
        let src = if self.mark_ctx < 0 {
            65534u64
        } else {
            self.mark_ctx as u64
        };
        let row = self.um_row(src);
        let k = h & 0xFFFFFFFFFFFFFFFEu64 | def as u64;
        let mix = k ^ (row as u64 + 1).wrapping_mul(0x9E3779B97F4A7C15u64);
        if self.tn_seen.len() == 0 {
            self.tn_seen.resize_default(1024);
        }
        let slot = (mix >> 54) as usize;
        if self.tn_seen[slot] == mix {
            return;
        }
        self.tn_seen.set(slot, mix);
        self.tn_key.push(k);
        self.tn_row.push(row as u32);
    }

    // True when the current context recently recorded the aggregate `(pm, t)` of the same kind
    // (`def`) under spelling state `g`: 0 for a concrete type (its name, and so its key, is a
    // function of the pool type alone), else the substitution generation. Records the query
    // otherwise. The caller checked `tn_on` and `no_edges`.
    fn tn_recent(self: &mut Self, pm: ModuleId, t: TypeId, def: bool, g: u64) bool {
        if self.tn_pre.len() == 0 {
            self.tn_pre.resize_default(1024);
        }
        let row = if self.mark_ctx < 0 {
            0xFFFFu64
        } else {
            self.mark_ctx as u64
        };
        let mr = ((row << 1 | def as u64) + 1).wrapping_mul(0x9E3779B97F4A7C15u64);
        let mt = (pm as u64 << 32 | t as u64).wrapping_mul(0xC2B2AE3D27D4EB4Fu64);
        let mix = mr ^ mt ^ g.wrapping_mul(0x165667B19E3779F9u64);
        let slot = (mix >> 54) as usize;
        if self.tn_pre[slot] == mix {
            return true;
        }
        self.tn_pre.set(slot, mix);
        return false;
    }

    /// Record that the current context needs the complete definition of `(pm, t)`: the text
    /// uses a value of it without spelling its type (a member access through a pointer, a
    /// dereference, a call result used in place).
    pub(package) fn need_ty(self: &mut Self, pm: ModuleId, t: TypeId) {
        if !self.tn_on || self.no_edges || t == TYPE_NONE {
            return;
        }
        let y = *unsafe (*self.p().module_ast_const(pm)).type_at(t);
        // An instance's name is a function of the pool type and the substitutions.
        let fixed = y.concrete && (y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM);
        if (fixed || y.kind == TypeKind::TYPE_INSTANCE) && self.tn_recent(
            pm,
            t,
            true,
            pick(y.concrete, 0, self.subs_gen),
        ) {
            return;
        }
        let h = self.def_key(pm, t);
        if h != 0 {
            self.need_name(h, true);
        }
    }

    /// The FNV of the C name whose definition a by-value use of `(pm, t)` needs under the active
    /// substitutions (an aggregate, an instance, an array's element, a capturing closure's
    /// environment), spelled with no side effect; 0 when it has none (a C header defines it,
    /// or it is no aggregate).
    pub(package) fn def_key(self: &mut Self, pm: ModuleId, t: TypeId) u64 {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return 0;
        }
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        if y.kind == TypeKind::TYPE_ARRAY {
            let h0 = self.hide_from(env, rm, rt);
            let k = self.def_key(rm, y.as_data.arr.elem);
            self.unhide(h0);
            return k;
        }
        if y.kind == TypeKind::TYPE_SIMD {
            // A vector's definition is its pack (`vec_pack`), named as its symbol segment.
            let h0 = self.hide_from(env, rm, rt);
            let mut nm = String::new();
            let ne = replace(&mut self.no_edges, true);
            let ok = self.type_m(rm, rt, &mut nm);
            self.no_edges = ne;
            self.unhide(h0);
            return pick(ok, fnv(&nm), 0u64);
        }
        let mut key: u64 = 0;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return self.decl_key(y.module, y.as_data.decl);
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            if y.concrete {
                key = 1u64 << 62 | rm as u64 << 32 | rt as u64;
            }
        } else if y.kind == TypeKind::TYPE_FUNCTION {
            let cf = unsafe (*self.p().module_ast_const(y.module)).closure_fact(y.as_data.decl);
            if cf == null || unsafe (&*cf).ncaps == 0 {
                return 0;
            }
            if y.fn_inst() {
                if y.concrete {
                    key = 1u64 << 62 | rm as u64 << 32 | rt as u64;
                }
            } else if self.clos_sfx.len() == 0 {
                key = 1u64 << 61 | y.module as u64 << 32 | y.as_data.decl as u64;
            }
        } else {
            return 0;
        }
        if key != 0 {
            switch self.tn_memo.get(&key) {
                Some(h) => {
                    return *h;
                },
                None => {},
            }
        }
        // Spell the name with no side effect: no use edge, no aggregate request.
        let h0 = self.hide_from(env, rm, rt);
        let agg = self.agg_on;
        let ne = self.no_edges;
        self.agg_on = false;
        self.no_edges = true;
        let mut nm = replace(&mut self.tn_buf, String::new());
        nm.clear();
        let mut ok = true;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *unsafe (*self.p().module_ast_const(rm)).instance(y.as_data.inst);
            ok = self.inst_name(rm, &it, &mut nm);
        } else {
            ok = self.closure_sym_ty(rm, &y, &mut nm);
            nm.push_str("_env");
        }
        self.no_edges = ne;
        self.agg_on = agg;
        self.unhide(h0);
        let h = if ok {
            fnv(&nm)
        } else {
            0u64
        };
        self.tn_buf = nm;
        if ok && key != 0 {
            self.tn_memo.insert(key, h);
        }
        return h;
    }

    // `def_key` of the non-generic aggregate `decl` of module `m` (0 for an extern one).
    fn decl_key(self: &mut Self, m: ModuleId, decl: NodeId) u64 {
        if unsafe (*self.p().module_ast_const(m)).ext(decl).aggregate.is_extern {
            return 0;
        }
        let key = 1u64 << 63 | m as u64 << 32 | decl as u64;
        return switch self.tn_memo.get(&key) {
            Some(v) => *v,
            None => {
                let ne = self.no_edges;
                self.no_edges = true;
                let mut nm = replace(&mut self.tn_buf, String::new());
                nm.clear();
                self.qualified(m, unsafe (*self.p().module_ast_const(m)).ext_name(decl), &mut nm);
                self.no_edges = ne;
                let h9 = fnv(&nm);
                self.tn_buf = nm;
                self.tn_memo.insert(key, h9);
                h9
            },
        };
    }

    /// The module whose complete type definitions a by-value use of `t` needs: an aggregate's
    /// declaring module, a generic instance's declaring module, an array's element owner, a
    /// capturing closure's module (its env struct is the value); -1 for everything else.
    pub(package) fn owner_dep(self: &mut Self, pm: ModuleId, t: TypeId) i32 {
        let mut rm = pm;
        let mut rt = t;
        if !self.resolve(pm, t, &mut rm, &mut rt) {
            return -1;
        }
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return y.module;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            return unsafe (*self.p().module_ast_const(rm)).instance(y.as_data.inst).module;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.owner_dep(rm, y.as_data.arr.elem);
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let cf = unsafe (*self.p().module_ast_const(y.module)).closure_fact(y.as_data.decl);
            if cf != null && unsafe (&*cf).ncaps != 0 {
                return y.module;
            }
        }
        return -1;
    }

    /// Merge a parallel shard's aggregate requests `[a0, a1)` and dyn requests `[d0, d1)` from `o`
    /// into this mangler (the master), deduplicating through the shared gates.
    pub(package) fn sh_merge_range(self: &mut Self, o: &mut Mangler, a0: usize, a1: usize, d0: usize, d1: usize) {
        for i in a0..a1 {
            let k = o.sh_agg_k[i];
            let fresh = switch self.agg_seen.get(&k) {
                Some(_v) => false,
                None => true,
            };
            if fresh {
                self.agg_seen.insert(k, 1);
                let ar = o.agg_reqs.index_mut(i);
                let moved = replace(
                    ar,
                    AggReq { pm: 0, it: TyInstance { module: 0, decl: NODE_NONE, n: 0 }, subs: Vector::<MSub>::new() },
                );
                self.agg_reqs.push(moved);
            }
        }
        for i in d0..d1 {
            self.dyn_reqs.push(*o.dyn_reqs.at(i));
        }
    }

    // A cross-TU symbol spelling of module `m`: record the (spelling TU -> owner module) edge so the
    // writer can prune TUs no KEPT TU references (65534 = the shared instance TU) and give the TU the
    // owner's type or prototype header.
    fn spell_edge(self: &mut Self, m: ModuleId) {
        let ty = self.type_depth != 0;
        let enc = pick(ty, m | 0x8000, m);
        if !self.no_edges && (ty || self.seg_depth == 0) {
            self.mark_used(enc);
        }
    }

    /// Append module `m`'s symbol prefix (empty for a single-module build) and record the cross-TU
    /// use edge when a mark context is active: a type edge inside a C type spelling, none inside
    /// a symbol segment, else a symbol edge.
    pub(package) fn modpfx(self: &mut Self, m: ModuleId, out: &mut String) {
        self.spell_edge(m);
        if !self.mangle && !self.p().is_rt(m) && !self.p().prelude_dep(m as usize) || self.p().modules.at(m as usize).prelude {
            return;
        }
        let _ = self.short_table();
        let lo = (unsafe self.pfx_at[m as usize]) as usize;
        let hi = (unsafe self.pfx_at[m as usize + 1]) as usize;
        if lo < hi {
            out.push_str(unsafe str::from_raw(self.pfx_bytes + lo, hi - lo));
        }
    }

    /// The identifier at `s` in module `m`'s source, suffixed with one `_` when it is a C keyword, a
    /// standard-header macro name or, in a non-prelude module, a name the package index lists as
    /// shadowing a prelude symbol (`PkgIndex.shadow`), or one of them followed by underscores
    /// (`escaped_stem`).
    pub(package) fn ident(self: &mut Self, m: ModuleId, s: tok::Span, out: &mut String) {
        let src = self.p().modules.at(m as usize).source.as_str();
        let txt = src.slice(s.start as usize, s.end as usize);
        out.push_str(txt);
        let sh = self.shadows(m);
        if txt.len() >= 0x8000 {
            if escaped_stem(txt, |w: str| c_keyword(w) || c_std_macro(w) || sh && self.shadowed(w)) {
                out.push_str("_");
            }
            return;
        }
        if self.esc_seen.len() == 0 {
            self.esc_seen.resize_default(ESC_SLOTS);
        }
        let k = m as u64 << 48 | s.start as u64 << 16 | txt.len() as u64 << 1;
        let slot = ((m as u64 << 32 | s.start as u64).wrapping_mul(0x9E3779B97F4A7C15u64) >> 52) as usize;
        let mut v = self.esc_seen[slot];
        if (v & 0xFFFFFFFFFFFFFFFEu64) != k {
            v = k | escaped_stem(txt, |w: str| c_keyword(w) || c_std_macro(w) || sh && self.shadowed(w)) as u64;
            self.esc_seen.set(slot, v);
        }
        if (v & 1) != 0 {
            out.push_str("_");
        }
    }

    // Whether the identifiers of module `m` take the shadow escape: a program module of a package whose
    // index lists shadowing names. Never the runtime, whose C then does not depend on the program's names.
    const fn shadows(self: &Self, m: ModuleId) bool {
        return self.p().idx().shadow.len() != 0 && !self.p().modules.at(m as usize).prelude && !self.p().is_rt(m);
    }

    // Whether `w` is a non-prelude top-level name that a prelude declaration also has (`PkgIndex.shadow`).
    fn shadowed(self: &Self, w: str) bool {
        let s = self.p().idx().syms.find(w);
        return s != loader::SYM_NONE && self.p().idx().shadow.contains(&s);
    }

    // Whether `w` begins prelude C symbols `w__..`: a prelude type's, interface's or generic function's
    // name (`PkgIndex.pl_stems`: `String__new`, `replace__u64`) or a builtin type's (`i32__cmp`).
    fn prelude_stem(self: &Self, w: str) bool {
        for i in 0..BuiltinType::BT_COUNT as i32 {
            if bt_name(i as BuiltinType) == w {
                return true;
            }
        }
        let s = self.p().idx().syms.find(w);
        return s != loader::SYM_NONE && self.p().idx().pl_stems.contains(&s);
    }

    /// The C member field `fid` of module `m` names: the `@import` pin of a header type's field
    /// (`Ast.has_member_pins`), else the field's name as `ident` spells it.
    pub(package) fn field_ident(self: &mut Self, m: ModuleId, fid: NodeId, out: &mut String) {
        let a = self.p().module_ast_const(m);
        if unsafe (*a).has_member_pins && self.sym_override(m, fid, out) {
            return;
        }
        self.ident(m, unsafe (*a).at_const(unsafe (*a).at_const(fid).as_data.field.name).as_data.name.text, out);
    }

    /// An extern name as C spells it: the declared symbol, suffixed only when it is a C keyword. A
    /// standard-header macro of that name stays, since C code naming the symbol sees the same macro.
    pub(package) fn c_ident(self: &mut Self, m: ModuleId, s: tok::Span, out: &mut String) {
        let src = self.p().modules.at(m as usize).source.as_str();
        let txt = src.slice(s.start as usize, s.end as usize);
        out.push_str(txt);
        if c_keyword(txt) {
            out.push_str("_");
        }
    }

    /// `<modpfx><Ident>` where the ident is `name_node`'s name span in its owner module.
    pub(package) fn qualified(self: &mut Self, owner: ModuleId, name_node: NodeId, out: &mut String) {
        let st = out.len();
        self.modpfx(owner, out);
        let bare = out.len() == st;
        let s = unsafe (*self.p().module_ast_const(owner)).at_const(name_node).as_data.name.text;
        self.ident(owner, s, out);
        if bare {
            self.lib_escape(out, st);
        }
    }

    // Suffix one `_` to the unprefixed file-scope symbol `out[st..]` when a header the emitted C
    // includes declares that name: the symbol would redeclare it.
    /// Whether a header the emitted C always includes declares `name` (`C_LIB_NAMES`, `c_lib_family`).
    /// Whether a header the emitted C includes declares `name` at the build's POSIX level.
    pub(package) fn c_lib_declared(self: &Self, name: str) bool {
        return c_lib_family(name) || self.lib_names.get().contains(&name) && !word_in(C_EXT_NAMES, name);
    }

    fn lib_escape(self: &Self, out: &mut String, st: usize) {
        let sym = out.as_str().slice(st, out.len());
        if escaped_stem(sym, |w: str| c_lib_family(w) || self.lib_names.get().contains(&w)) {
            out.push_str("_");
        }
    }

    fn closure_sym_base(self: &mut Self, m: ModuleId, id: NodeId, out: &mut String) {
        self.modpfx(m, out);
        // By its owner's name key and offset (`graph::items::stable_name`): an item added or removed
        // elsewhere in its module renames no closure.
        let at = out.len();
        out.push_str("closure_s");
        if !gitems::stable_name(self.p(), m, id, out) {
            out.truncate(at);
            if Ast::in_body(id) {
                out.push_str("closure_b");
                out.push_u64(id & NODE_BODY_MASK);
            } else {
                out.push_str("closure_");
                out.push_u64(id);
            }
        }
    }

    /// Hoisted closure symbol for closure type `y` (pool `pm`): appends `FN_INST`'s enclosing
    /// generic arguments when parameterized, else the active `clos_sfx` when `y`'s node is local.
    pub(package) fn closure_sym_ty(self: &mut Self, pm: ModuleId, y: &Ty, out: &mut String) bool {
        let st = out.len();
        self.closure_sym_base(y.module, y.as_data.decl, out);
        if y.fn_inst() {
            let it = *unsafe (*self.p().module_ast_const(pm)).instance(y.as_data.fnp.sig);
            for i in 0..it.n {
                out.push_str("__");
                if !self.type_m(pm, unsafe it.args[i as usize], out) {
                    out.truncate(st);
                    return false;
                }
            }
            return true;
        }
        if self.clos_sfx.len() != 0 {
            for i in 0..self.clos_ids.len() {
                if *self.clos_ids.at(i) == y.as_data.decl {
                    out.push_string(&self.clos_sfx);
                    break;
                }
            }
        }
        return true;
    }

    /// `<modpfx>closure_<node>` (`closure_b<index>` for a closure of the body arena): a hoisted
    /// closure's C symbol (generic-instantiation suffixes come from `FN_INST` when parameterized,
    /// else `clos_sfx` for local closures).
    pub(package) fn closure_sym(self: &mut Self, m: ModuleId, id: NodeId, out: &mut String) {
        if !Ast::in_body(id) {
            let ct = unsafe (*self.p().module_ast_const(m)).type_of(id);
            if ct != TYPE_NONE {
                let cy = *unsafe (*self.p().module_ast_const(m)).type_at(ct);
                if cy.fn_inst() {
                    let _ = self.closure_sym_ty(m, &cy, out);
                    return;
                }
            }
        }
        self.closure_sym_base(m, id, out);
        if self.clos_sfx.len() != 0 {
            for i in 0..self.clos_ids.len() {
                if *self.clos_ids.at(i) == id {
                    out.push_string(&self.clos_sfx);
                    break;
                }
            }
        }
    }

    /// The symbol-alphabet spelling of pool type `(pm, t)`, as a symbol segment (see `seg_depth`;
    /// `type_name` spells a C type name). False when `t` is outside the frozen subset (symbolic,
    /// or a form not yet frozen); `out` may then hold a partial spelling the caller must discard.
    pub(package) fn type_m(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        self.seg_depth += 1;
        let r = self.type_m_i(pm, t, out);
        self.seg_depth -= 1;
        return r;
    }

    /// `type_m` for a C type name the output spells: records type edges.
    pub(package) fn type_name(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        self.type_depth += 1;
        let top = self.own_top;
        self.own_top = self.seg_depth == 0;
        let r = self.type_m(pm, t, out);
        self.own_top = top;
        self.type_depth -= 1;
        return r;
    }

    fn type_m_i(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        let a = self.p().module_ast_const(pm);
        let y = *unsafe (*a).type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            out.push_str(bt_name(unsafe y.as_data.builtin));
            // A range pattern type as an argument may change the instance's layout (a niche).
            return !y.has_pat() || self.pat_segment(pm, y.pat(), out);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let nm = unsafe (*self.p().module_ast_const(y.module)).ext_name(y.as_data.decl);
            self.qualified(y.module, nm, out);
            self.variant_segment(pm, &y, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            // `&T` and `&mut T` are distinct C types (`const T*` vs `T*`), so they mangle apart.
            let mut is_const = y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8;
            if y.kind == TypeKind::TYPE_REFERENCE {
                is_const = y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
            }
            out.push_str(if_s(is_const, "ptr_", "ptrm_"));
            return self.type_m(pm, y.as_data.elem, out);
        }
        if y.kind == TypeKind::TYPE_SLICE {
            out.push_str("slice_");
            return self.type_m(pm, y.as_data.elem, out);
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let n = self.arr_len(pm, &y);
            if n >= 0 {
                out.push_str("arr");
                out.push_u64(n as u64);
                out.push_str("_");
            } else if self.pat_params && y.arr_sym() {
                // A conformance pattern's length spells its parameter (`iface_suffix`).
                out.push_str("arr");
                if !self.type_m(pm, y.as_data.arr.len, out) {
                    return false;
                }
                out.push_str("_");
            } else if self.macro_on {
                out.push_str("arr_");
            } else {
                return false;
            }
            return self.type_m(pm, y.as_data.arr.elem, out);
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *unsafe (*a).instance(y.as_data.inst);
            let ok = self.inst_name(pm, &it, out);
            self.variant_segment(pm, &y, out);
            return ok;
        }
        if y.is_vec() {
            // `__sc_v<N>_<lane>` and `__sc_mask<N>`: the runtime's reserved prefix, which no user type
            // spells.
            let n = self.arr_len(pm, &y);
            if n < 0 && !(self.pat_params && y.arr_sym()) {
                return false;
            }
            out.push_str(if_s(y.kind == TypeKind::TYPE_SIMD, "__sc_v", "__sc_mask"));
            if n >= 0 {
                out.push_u64(n as u64);
            } else if !self.type_m(pm, y.as_data.arr.len, out) {
                return false;
            }
            if y.kind == TypeKind::TYPE_MASK {
                return true;
            }
            out.push_str("_");
            return self.type_m(pm, y.as_data.arr.elem, out);
        }
        if y.fn_sig() {
            // `fn[m]<params>[r[<results>]]`, then each result and parameter: a signature's
            // spelling, whatever wrote it.
            let nr = unsafe (*a).sig_len(&y, true);
            let np = unsafe (*a).sig_len(&y, false);
            out.push_str(if_s((y.qualifier & FN_MOVE) != 0, "fnm", "fn"));
            out.push_u64(np);
            if nr != 0 {
                out.push_str("r");
                if nr != 1 {
                    out.push_u64(nr);
                }
            }
            for i in 0..nr + np {
                out.push_str("_");
                let st = if i < nr {
                    unsafe (*a).sig_at(&y, true, i)
                } else {
                    unsafe (*a).sig_at(&y, false, i - nr)
                };
                if !self.type_m(pm, st, out) {
                    return false;
                }
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let cf = unsafe (*self.p().module_ast_const(y.module)).closure_fact(y.as_data.decl);
            if cf != null && unsafe (&*cf).is_closure {
                return self.closure_sym_ty(pm, &y, out);
            }
            if cf == null && unsafe (*self.p().module_ast_const(y.module)).at_const(y.as_data.decl).kind == NodeKind::NODE_FUNCTION {
                self.qualified(y.module, unsafe (*self.p().module_ast_const(y.module)).ext_name(y.as_data.decl), out);
                return true;
            }
            out.push_str("fnt");
            out.push_u64(y.module);
            out.push_str("_");
            if !gitems::stable_name(self.p(), y.module, y.as_data.decl, out) {
                out.push_u64(y.as_data.decl);
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_CONST {
            push_cval(out, y.as_data.value, y.cbt());
            return true;
        }
        if y.kind == TypeKind::TYPE_FIELD_PROJECTION {
            // Reaching the mangler unresolved is an upstream bug; the distinctive symbol makes the
            // C error name the problem (mirrors the established emitter).
            out.push_str("__sc_unresolved_field_projection_");
            out.push_u64(y.as_data.proj.binder);
            return true;
        }
        if y.kind == TypeKind::TYPE_DYN {
            if y.qualifier == TypeQualifier::TYPE_QUAL_MUT as u8 {
                out.push_str("dynm_");
            } else if y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8 {
                out.push_str("dyn_");
            } else {
                out.push_str("dynb_");
            }
            return self.dyn_stem(pm, &y, out);
        }
        if self.pat_params && y.kind == TypeKind::TYPE_GENERIC {
            out.push_str("_P");
            self.generic_param_name(&y, out);
            return true;
        }
        if self.pat_params && y.kind == TypeKind::TYPE_CONST_EXPR {
            // `_E<k>`, then `_<c>_P<name>` per term, then `_D<div>`; each i128 as its two limbs.
            let l = *unsafe (*a).const_lin_at(y.as_data.inst);
            out.push_str("_E");
            push_i128_limbs(out, &l.k);
            for i in 0..l.n {
                out.push_str("_");
                push_i128_limbs(out, &unsafe l.c[i as usize]);
                out.push_str("_P");
                let pa = self.p().module_ast_const(unsafe l.p[i as usize].module);
                self.ident(
                    unsafe l.p[i as usize].module,
                    unsafe (*pa).at_const(unsafe (*pa).ext_name(unsafe l.p[i as usize].node)).as_data.name.text,
                    out,
                );
            }
            out.push_str("_D");
            push_i128_limbs(out, &l.div);
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_ASSOC {
            // Const-bound params fold HERE: each frame's payload grounds strictly below its own
            // env boundary (resolve-then-fold would re-apply the frame on its own payload).
            let mut cv: i64 = 0;
            let mut bt = BuiltinType::BT_COUNT;
            if y.kind == TypeKind::TYPE_GENERIC && self.fold_generic_d(&y, &mut cv, &mut bt, 0, self.subs.len()) {
                push_cval(out, cv, bt);
                return true;
            }
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            let mut env: usize = 0;
            if self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
                let h0 = self.hide_from(env, rm, rt);
                let ok = self.type_m(rm, rt, out);
                self.unhide(h0);
                return ok;
            }
            if self.macro_on && y.kind == TypeKind::TYPE_GENERIC {
                out.push_byte(1);
                out.push_str("_SCM_");
                self.generic_param_name(&y, out);
                return true;
            }
            // Unbound params never name symbols.
            return false;
        }
        if y.kind == TypeKind::TYPE_CONST_EXPR {
            let mut v: i64 = 0;
            let mut bt = BuiltinType::BT_COUNT;
            if !self.fold_cexpr(pm, t, &mut v, &mut bt) {
                return false;
            }
            push_cval(out, v, bt);
            return true;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            // Each opaque type by its name: two register types (`@value`) differ in every symbol.
            let da = self.p().module_ast_const(y.module);
            out.push_str("o");
            self.ident(
                y.module,
                unsafe (*da).at_const(unsafe (*da).at_const(y.as_data.decl).as_data.type_alias.name).as_data.name.text,
                out,
            );
            return true;
        }
        out.push_str("v");
        return true;
    }

    // The source name of the generic-param decl behind an unresolved TYPE_GENERIC.
    fn generic_param_name(self: &mut Self, y: &Ty, out: &mut String) {
        let da = self.p().module_ast_const(y.module);
        self.ident(y.module, unsafe (*da).at_const(unsafe (*da).ext_name(y.as_data.decl)).as_data.name.text, out);
    }

    /// True when argument `i` of an instance of aggregate `(dm, dn)`, resolved to `(am, at)`, is the
    /// struct its parameter defaults to: instance names elide such trailing arguments (`A = Global`:
    /// `Vector<T, Global>` -> `Vector__T`). One value per position elides, so the names stay distinct.
    pub(package) const fn is_default_arg(self: &Self, dm: ModuleId, dn: NodeId, i: u32, am: ModuleId, at: TypeId) bool {
        let y = *unsafe (*self.p().module_ast_const(am)).type_at(at);
        let da = self.p().module_ast_const(dm);
        let gens = unsafe (*da).ext(dn).aggregate.generics;
        if y.kind != TypeKind::TYPE_STRUCT || i >= gens.len {
            return false;
        }
        let d = unsafe (*da).ext(unsafe (*da).list(gens)[i as usize]).generic_param.default_type;
        if d == NODE_NONE {
            return false;
        }
        let r = unsafe (*da).resolution_def(d);
        return r.node == y.as_data.decl && r.module == y.module;
    }

    /// True when `(pm, t)` is the prelude `Global` allocator type.
    pub(package) const fn is_global(self: &Self, pm: ModuleId, t: TypeId) bool {
        let y = *unsafe (*self.p().module_ast_const(pm)).type_at(t);
        return y.kind == TypeKind::TYPE_STRUCT && y.module == self.ph_global.mid && y.as_data.decl == self.ph_global.node;
    }

    /// The dyn family's shared stem: the qualified interface (or the structural `dynfn` signature
    /// spelling), then each instance argument, deliberately NOT resolved.
    pub(package) fn dyn_stem(self: &mut Self, pm: ModuleId, dy: &Ty, out: &mut String) bool {
        self.seg_depth += 1;
        let r = self.dyn_stem_i(pm, dy, out);
        self.seg_depth -= 1;
        return r;
    }

    fn dyn_stem_i(self: &mut Self, pm: ModuleId, dy: &Ty, out: &mut String) bool {
        let a = self.p().module_ast_const(pm);
        let it = *unsafe (*a).instance(dy.as_data.inst);
        if it.decl == NODE_NONE {
            // A `dyn fn`: its signature's spelling.
            out.push_str("dyn");
            return self.type_m(pm, it.args[0], out);
        }
        let da = self.p().module_ast_const(it.module);
        self.qualified(it.module, unsafe (*da).ext_name(it.decl), out);
        return self.args_m(pm, &it, it.n, out);
    }

    /// Append `__<arg>` for the first `n` args of `it`; false when an arg has no spelling.
    pub(package) fn args_m(self: &mut Self, pm: ModuleId, it: &TyInstance, n: u8, out: &mut String) bool {
        for i in 0..n {
            out.push_str("__");
            if !self.type_m(pm, unsafe it.args[i as usize], out) {
                return false;
            }
        }
        return true;
    }
    // A non-capturing function value's C declarator: `<ret> (*<decl>)(<params>)`. Reads the
    // declaring pool directly; pool-parametric spelling needs no reintern. A void return spells straight
    // into `out`; any other return wraps the declarator, which is built in a pooled buffer.
    fn fn_ptr_ctype(self: &mut Self, pm: ModuleId, y: &Ty, decl: str, out: &mut String) bool {
        // A function-pointer type reads its signature record in its own pool `pm`; a function or
        // closure item its declaration (or recorded facts) in its declaring module.
        let sm = pick(y.fn_sig(), pm, y.module);
        let fa = self.p().module_ast_const(sm);
        let cf = unsafe (*fa).closure_fact(y.as_data.decl);
        let cn = self.push_closure_subs(pm, y);
        let nr = sig_len(fa, y, cf, true);
        let rty = if nr == 1 {
            sig_ty(fa, y, cf, true, 0)
        } else {
            TYPE_NONE
        };
        if nr > 1 || nr == 1 && self.arr_result(sm, rty) {
            // Multiple results or a fixed array return in a carrier (`ret_pack`).
            let mut tys = Vector::<TypeId>::with_capacity(nr as usize);
            for i in 0..nr {
                tys.push(sig_ty(fa, y, cf, true, i));
            }
            let st = out.len();
            let pd = replace(&mut self.ptr_depth, 1);
            let mut ok = self.ret_pack(sm, &tys, out);
            self.ptr_depth = pd;
            if ok {
                out.push_str(" ");
                ok = self.fn_ptr_decl(sm, fa, y, cf, decl, out);
            }
            if !ok {
                out.truncate(st);
            }
            if cn != 0 {
                self.pop_subs(cn);
            }
            return ok;
        }
        if rty == TYPE_NONE || self.is_zst(sm, rty) {
            let st = out.len();
            out.push_str("void ");
            let ok = self.fn_ptr_decl(sm, fa, y, cf, decl, out);
            if !ok {
                out.truncate(st);
            }
            if cn != 0 {
                self.pop_subs(cn);
            }
            return ok;
        }
        let mut inner = switch self.fp_bufs.pop() {
            Some(b) => b,
            None => String::new(),
        };
        let ok = self.fn_ptr_decl(sm, fa, y, cf, decl, &mut inner) && self.ret_ctype(sm, rty, &inner, out);
        inner.truncate(0);
        self.fp_bufs.push(inner);
        if cn != 0 {
            self.pop_subs(cn);
        }
        return ok;
    }

    // `(*<decl>)(<params>)` of function value type `y` into `dst`. Zero-sized by-value params take no
    // slot (must match every lowered sig).
    fn fn_ptr_decl(
        self: &mut Self,
        sm: ModuleId,
        fa: *const Ast,
        y: &Ty,
        cf: *const ClosureFact,
        decl: str,
        dst: &mut String,
    ) bool {
        dst.push_str("(*");
        dst.push_str(decl);
        dst.push_str(")(");
        let st = dst.len();
        for i in 0..sig_len(fa, y, cf, false) {
            let pty = sig_ty(fa, y, cf, false, i);
            if self.is_zst(sm, pty) {
                continue;
            }
            if dst.len() != st {
                dst.push_str(", ");
            }
            if !self.param_ctype(sm, pty, "", dst) {
                return false;
            }
        }
        if dst.len() == st {
            dst.push_str("void");
        }
        dst.push_str(")");
        return true;
    }

    /// A `@export`/`@import` symbol pin: the attribute string verbatim. False when `owner`
    /// carries neither.
    pub(package) fn sym_override(self: &mut Self, m: ModuleId, owner: NodeId, out: &mut String) bool {
        if self.pin_built.len() == 0 {
            self.pin_built.resize_default(self.p().modules.len());
        }
        let a = self.p().module_ast_const(m);
        if !self.pin_built[m as usize] {
            self.pin_built.set(m as usize, true);
            for i in 0..unsafe (*a).attrs.len() {
                let at = unsafe (*a).attrs.at(i);
                let k = skey_mix(0, m as u64 << 32 | at.owner as u64);
                let pin = at.kind == AttrKind::ATTR_EXPORT as u8 || at.kind == AttrKind::ATTR_IMPORT as u8;
                if pin && !self.pin_idx.contains_key(&k) {
                    self.pin_idx.insert(k, i as u64);
                }
            }
        }
        let ai: i64 = switch self.pin_idx.get(&skey_mix(0, m as u64 << 32 | owner as u64)) {
            Some(v) => (*v) as i64,
            None => -1,
        };
        if ai < 0 {
            return false;
        }
        let at = unsafe (*a).attrs.at(ai as usize);
        let src = self.p().modules.at(m as usize).source.as_str();
        out.push_str(src.slice(at.str_span.start as usize, at.str_span.end as usize));
        return true;
    }

    // The number of `from`/`try_from` (or same-named) methods across all extends targeting
    // (tmod, tdecl), scanning the target's module then `cur`: the two-module
    // compromise for overload counting without a package-wide walk. `name` is a span in `nmod`.
    fn overload_count(self: &mut Self, cur: ModuleId, tmod: ModuleId, tdecl: NodeId, nmod: ModuleId, name: tok::Span) i32 {
        let ntxt = self.p().modules.at(nmod as usize).source.as_str().slice(name.start as usize, name.end as usize);
        let mut key = 0xcbf29ce484222325u64;
        key = (key ^ cur as u64).wrapping_mul(1099511628211u64);
        key = (key ^ tmod as u64).wrapping_mul(1099511628211u64);
        key = (key ^ tdecl as u64).wrapping_mul(1099511628211u64);
        for i in 0..ntxt.len() {
            key = (key ^ ntxt.byte_at(i) as u64).wrapping_mul(1099511628211u64);
        }
        let hit = switch self.ovl_memo.get(&key) {
            Some(v) => (*v) as i64,
            None => (-1) as i64,
        };
        if hit >= 0 {
            return hit as i32;
        }
        let mut n: i32 = 0;
        let ns = pick(tmod == cur, 1, 2);
        let mut dummy_ext = NODE_NONE;
        let mut dummy_mid = NODE_NONE;
        for s in 0..ns {
            let m = pick(s == 1, cur, tmod);
            n += self.scan_extend_methods(m, tmod, tdecl, ntxt, false, &mut dummy_ext, &mut dummy_mid);
        }
        self.ovl_memo.insert(key, n as u64);
        return n;
    }

    // Count (or stop at first when `first_only`) methods named `ntxt` in `NODE_EXTEND` items of
    // module `m` targeting `(tmod, tdecl)`.
    fn scan_extend_methods(
        self: &Self,
        m: ModuleId,
        tmod: ModuleId,
        tdecl: NodeId,
        ntxt: str,
        first_only: bool,
        out_ext: &mut NodeId,
        out_mid: &mut NodeId,
    ) i32 {
        let a = self.p().module_ast_const(m);
        let msrc = self.p().modules.at(m as usize).source.as_str();
        let items = unsafe (*a).at_const((*a).root).as_data.program.items;
        let mut n: i32 = 0;
        for i in 0..items.len {
            let iid = unsafe (*a).list(items)[i as usize];
            if unsafe (*a).at_const(iid).kind != NodeKind::NODE_EXTEND || unsafe (*a).ext(iid).extend_def.target_type == NODE_NONE {
                continue;
            }
            let tg = self.ext_target(m, iid);
            if tg.module != tmod || tg.node != tdecl {
                continue;
            }
            let ms = unsafe (*a).ext(iid).extend_def.items;
            for j in 0..ms.len {
                let mid = unsafe (*a).list(ms)[j as usize];
                if unsafe (*a).at_const(mid).kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let s2 = unsafe (*a).at_const(unsafe (*a).ext_name(mid)).as_data.name.text;
                if msrc.slice(s2.start as usize, s2.end as usize) == ntxt {
                    n += 1;
                    if first_only {
                        *out_ext = iid;
                        *out_mid = mid;
                        return n;
                    }
                }
            }
        }
        return n;
    }

    // Collision-conditional conformance suffix: when several extends of one target define the same
    // method name through different interface instantiations, the symbol carries the interface
    // name and its type arguments. `from`/`try_from` keep the param-derived conv suffix instead.
    fn iface_suffix(self: &mut Self, fm: ModuleId, fnode: NodeId, out: &mut String) bool {
        let ext = (self.owner_of(fm, fnode) >> 32) as NodeId;
        let a = self.p().module_ast_const(fm);
        if ext == NODE_NONE {
            return true;
        }
        let ity = unsafe (*a).ext(ext).extend_def.interface_type;
        if ity == NODE_NONE {
            return true;
        }
        let name = unsafe (*a).at_const(unsafe (*a).ext_name(fnode)).as_data.name.text;
        let src = self.p().modules.at(fm as usize).source.as_str();
        let ntxt = src.slice(name.start as usize, name.end as usize);
        if ntxt == "from" || ntxt == "try_from" {
            return true;
        }
        let tg = self.ext_target(fm, ext);
        if tg.node == NODE_NONE || self.overload_count(fm, tg.module, tg.node, fm, name) < 2 {
            return true;
        }
        let tr = unsafe (*a).resolution_def(ity);
        if tr.node == NODE_NONE {
            return true;
        }
        out.push_str("__");
        let inm = unsafe (*self.p().module_ast_const(tr.module)).ext_name(tr.node);
        self.ident(tr.module, unsafe (*self.p().module_ast_const(tr.module)).at_const(inm).as_data.name.text, out);
        if unsafe (*a).at_const(ity).kind != NodeKind::NODE_TYPE_PATH {
            return true;
        }
        let args = unsafe (*a).at_const(ity).as_data.type_path.args;
        for i in 0..args.len {
            let aid = unsafe (*a).list(args)[i as usize];
            if unsafe (*a).at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            let t = unsafe (*a).type_of(aid);
            if t == TYPE_NONE {
                continue;
            }
            out.push_str("__");
            if !self.type_m(fm, t, out) {
                return false;
            }
        }
        return true;
    }

    /// 1 for std's `Int<128>` and 2 for its `UInt<128>` (`abi::int128`'s aggregates), which every C
    /// signature spells as C's `__int128` and `unsigned __int128` where the C compiler has them
    /// Whether `(m, t)` is std's `Int<N>` (1) or `UInt<N>` (2) with concrete bit width `N` (> 0),
    /// else `(0, 0)`.
    pub(package) fn wide_int_info(self: &Self, m: ModuleId, t: TypeId) (u8, u32) {
        if t == TYPE_NONE {
            return (0, 0);
        }
        let a = self.p().module_ast_const(m);
        let y = *unsafe (*a).type_at(t);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return (0, 0);
        }
        let it = *unsafe (*a).instance(y.as_data.inst);
        if it.n != 1 {
            return (0, 0);
        }
        // The width as the instance binds it: in a generic body's instance, through the substitution, and an
        // expression of a generic's parameters (`UInt<{F + 1}>`) folded as the instance's name folds it.
        let mut wm = m;
        let mut wt = it.args[0];
        if unsafe (*a).type_at(wt).kind != TypeKind::TYPE_CONST && !self.resolve(m, it.args[0], &mut wm, &mut wt) {
            return (0, 0);
        }
        let mut w: i64 = 0;
        let mut wbt = BuiltinType::BT_COUNT;
        if !self.fold_cval_at(wm, wt, &mut w, &mut wbt, self.subs.len()) || w <= 0 || w > 65536 {
            return (0, 0);
        }
        let pth = self.p().modules.at(it.module as usize).path.as_str();
        if pth != "__std::int" && pth != "std::int" {
            return (0, 0);
        }
        let da = self.p().module_ast_const(it.module);
        let sp = unsafe (*da).at_const(unsafe (*da).ext_name(it.decl)).as_data.name.text;
        let n = self.p().modules.at(it.module as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
        if n == "Int" {
            return (1, w as u32);
        }
        if n == "UInt" {
            return (2, w as u32);
        }
        return (0, 0);
    }

    /// (`SC_C128_S`, `SC_C128_U` of `super_rt.h`: `param_ctype`, `ret_ctype`); 0 for another type `t` of
    /// module `m`, an aggregate that holds one too.
    pub(package) fn c128_kind(self: &Self, m: ModuleId, t: TypeId) u8 {
        let (k, w) = self.wide_int_info(m, t);
        return ast::pick(w == 128, k, 0u8);
    }

    /// The C symbol of function `fnode` (module `fm`) with resolved extend target `target`
    /// (`target.node == NODE_NONE` = free function): pin | `[modpfx][Target__]name[suffix]`.
    /// Record that the text being written spells function `(fm, fnode)` (`fn_pred`): journaled for the
    /// per-TU cache, and queued once when the seed pass does not emit it.
    pub(package) fn fn_ref(self: &mut Self, fm: ModuleId, fnode: NodeId) {
        if self.fn_pred == null || self.no_edges || self.seg_depth != 0 {
            return;
        }
        if self.rec_on {
            let mut ev = RecEv::blank(RK_FNREF);
            ev.a = fm;
            ev.b = fnode;
            self.rec.push(ev);
        }
        let k = fm as u64 << 32 | fnode as u64;
        if unsafe (*self.fn_pred).contains(&k) || self.fn_seen.contains(&k) {
            return;
        }
        self.fn_seen.insert(k);
        self.fn_dem.push(DefId { module: fm, node: fnode });
    }

    /// Queue function `d`, which a shard's text named outside `fn_pred` (`fn_ref`), unless it is queued.
    pub(package) fn fn_take(self: &mut Self, d: DefId) {
        let k = d.module as u64 << 32 | d.node as u64;
        if !self.fn_seen.contains(&k) {
            self.fn_seen.insert(k);
            self.fn_dem.push(d);
        }
    }

    pub(package) fn fn_sym(self: &mut Self, fm: ModuleId, fnode: NodeId, target: DefId, out: &mut String) bool {
        let st = out.len();
        if !unsafe (*self.p().module_ast_const(fm)).ext(fnode).function.is_extern() {
            self.fn_ref(fm, fnode);
        }
        if self.sym_override(fm, fnode, out) {
            // An `@export` function is still its module's: the spelling unit needs that module's
            // prototype header, as for a prefixed symbol.
            if !unsafe (*self.p().module_ast_const(fm)).ext(fnode).function.is_extern() {
                self.spell_edge(fm);
            } else if !self.tracked_alloc(fm, out, st) {
                x_alias(self.p(), DefId { module: fm, node: fnode }, out, st);
            }
            return true;
        }
        let a = self.p().module_ast_const(fm);
        let fname = unsafe (*a).at_const(unsafe (*a).ext_name(fnode)).as_data.name.text;
        if unsafe (*a).ext(fnode).function.is_extern() {
            // An extern function IS its C symbol: never prefixed, never suffixed.
            self.c_ident(fm, fname, out);
            if !self.tracked_alloc(fm, out, st) {
                x_alias(self.p(), DefId { module: fm, node: fnode }, out, st);
            }
            return true;
        }
        let src = self.p().modules.at(fm as usize).source.as_str();
        let ftxt = src.slice(fname.start as usize, fname.end as usize);
        // Only the program entry is the C `main` the driver renames; any other `main` is ordinary.
        let is_main = target.node == NODE_NONE && ftxt == "main" && self.p().is_entry(fm, fnode);
        if !is_main {
            self.modpfx(fm, out);
        }
        let bare = !is_main && target.node == NODE_NONE && out.len() == st;
        if target.node != NODE_NONE {
            let bb = self.p().builtin_of_decl(target.module, target.node);
            if bb >= 0 {
                out.push_str(bt_name(bb as BuiltinType));
            } else if !self.spec_inst_name(fm, fnode, target, out) {
                let dn = unsafe (*self.p().module_ast_const(target.module)).at_const(target.node);
                let nm = if dn.kind == NodeKind::NODE_TYPE_ALIAS {
                    dn.as_data.type_alias.name
                } else {
                    unsafe (*self.p().module_ast_const(target.module)).ext_name(target.node)
                };
                self.ident(
                    target.module,
                    unsafe (*self.p().module_ast_const(target.module)).at_const(nm).as_data.name.text,
                    out,
                );
            }
            out.push_str("__");
        }
        self.ident(fm, fname, out);
        if bare {
            self.lib_escape(out, st);
        }
        let params = unsafe (*a).ext(fnode).function.params;
        let is_conv = ftxt == "from" || ftxt == "try_from";
        if is_conv && target.node != NODE_NONE && params.len != 0 {
            if self.overload_count(fm, target.module, target.node, fm, fname) < 2 {
                return true;
            }
            let p0 = unsafe (*a).list(params)[0];
            let p0ty = unsafe (*a).type_of(unsafe (*a).at_const(p0).as_data.parameter.ty);
            if p0ty == TYPE_NONE {
                return true;
            }
            out.push_str("__");
            return self.type_m(fm, p0ty, out);
        }
        if target.node != NODE_NONE {
            return self.iface_suffix(fm, fnode, out);
        }
        return true;
    }

    // An extern C `malloc`, `calloc`, `realloc` or `free` (the symbol at `out[st..]`) outside the runtime
    // spells the runtime's tracked entry `sc_lk_<name>` (std/rt/base.spc, declared by super_rt.h): every
    // allocation the program makes through C reaches the leak tracker. True when it renamed the symbol.
    fn tracked_alloc(self: &Self, fm: ModuleId, out: &mut String, st: usize) bool {
        let nm = out.as_str().slice(st, out.len());
        if self.p().is_rt(fm) || nm != "malloc" && nm != "calloc" && nm != "realloc" && nm != "free" {
            return false;
        }
        let name = String::from_str(nm);
        out.truncate(st);
        out.push_str("sc_lk_");
        out.push_string(&name);
        return true;
    }

    /// Spell into `out` the instance a non-generic extend of method `fnode` (module `fm`) writes as its
    /// target (`extend P<u8>`), so two such extends of one declaration name distinct functions, as the
    /// methods of generic extends spell their receiver's instance. False when the extend is generic or
    /// its target `target` names no instance.
    fn spec_inst_name(self: &mut Self, fm: ModuleId, fnode: NodeId, target: DefId, out: &mut String) bool {
        let ext = (self.owner_of(fm, fnode) >> 32) as NodeId;
        if ext == NODE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(fm);
        let ed = unsafe (*a).ext(ext).extend_def;
        let pat = unsafe (*a).type_of(ed.target_type);
        if ed.generics.len != 0 || pat == TYPE_NONE || unsafe (*a).type_at(pat).kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *unsafe (*a).instance(unsafe (*a).type_at(pat).as_data.inst);
        if it.module != target.module || it.decl != target.node {
            return false;
        }
        return self.inst_name(fm, &it, out);
    }

    /// The resolved extend target of method `fnode` in module `m`, or `node == NODE_NONE` when the
    /// function is free-standing. Plan-time item scan.
    pub(package) fn method_target(self: &mut Self, m: ModuleId, fnode: NodeId) DefId {
        let ext = (self.owner_of(m, fnode) >> 32) as NodeId;
        if ext == NODE_NONE {
            return DefId { module: m, node: NODE_NONE };
        }
        return self.ext_target(m, ext);
    }

    /// The declaration extend `ext` of module `m` targets: an alias target (`extend f128 as I`) names
    /// the type it stands for, as every receiver and call does; `node == NODE_NONE` when unresolved.
    pub(package) fn ext_target(self: &Self, m: ModuleId, ext: NodeId) DefId {
        let a = self.p().module_ast_const(m);
        let tn = unsafe (*a).ext(ext).extend_def.target_type;
        if tn == NODE_NONE {
            return DefId { module: m, node: NODE_NONE };
        }
        let d = unsafe (*a).resolution_def(tn);
        if d.node == NODE_NONE || unsafe (*self.p().module_ast_const(d.module)).at_const(d.node).kind != NodeKind::NODE_TYPE_ALIAS {
            return d;
        }
        let y = *unsafe (*a).type_at(unsafe (*a).type_of(tn));
        if y.kind == TypeKind::TYPE_BUILTIN {
            return DefId { module: self.p().core_module, node: self.p().builtin_decl(unsafe y.as_data.builtin) };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        let mut it = TyInstance {};
        if unsafe (*a).targs_of(unsafe (*a).type_of(tn), &mut it) {
            return DefId { module: it.module, node: it.decl };
        }
        return d;
    }

    /// The extend owning `fnode` (NODE_NONE when free-standing).
    pub(package) fn extend_of(self: &mut Self, m: ModuleId, fnode: NodeId) NodeId {
        return (self.owner_of(m, fnode) >> 32) as NodeId;
    }

    /// The interface declaring member `fnode` (its default body emits per conforming type), or
    /// NODE_NONE when the function is not an interface member.
    pub(package) fn in_interface(self: &mut Self, m: ModuleId, fnode: NodeId) NodeId {
        return (self.owner_of(m, fnode) & 0xFFFFFFFF) as NodeId;
    }

    /// Does the extend that owns `fnode` declare generic parameters (its methods emit per receiver
    /// instance, outside the frozen non-generic symbol families)?
    pub(package) fn in_generic_extend(self: &Self, m: ModuleId, fnode: NodeId) bool {
        return unsafe (*self.p().module_ast_const(m)).extend_arity(fnode) > 0;
    }

    /// Whether the extend that owns `fnode` is keyed (`ext_keyed`): a call names all of the extend's
    /// arguments, in order, ahead of the method's own.
    pub(package) fn in_keyed_extend(self: &mut Self, m: ModuleId, fnode: NodeId) bool {
        let ext = (self.owner_of(m, fnode) >> 32) as NodeId;
        return ext != NODE_NONE && ext_keyed(unsafe &*self.p().module_ast_const(m), ext);
    }

    // Scan every extend in the package conforming to `iface`: when `tgt.node != NODE_NONE`, keyed
    // conformances targeting `tgt`; otherwise generic blanket conformances (`ext_blanket`).
    fn scan_iface_confs(self: &Self, iface: DefId, tgt: DefId, out: &mut Vector<DefId>) {
        out.clear();
        let x = self.p().idx();
        for m in 0..self.p().modules.len() {
            let a = self.p().module_ast_const(m as ModuleId);
            for i in x.mod_exts[m]..x.mod_exts[m + 1] {
                let e = x.exts[i as usize];
                let ed = unsafe (*a).ext(e).extend_def;
                if ed.interface_type == NODE_NONE {
                    continue;
                }
                let tr = unsafe (*a).resolution_def(ed.interface_type);
                if tr.module != iface.module || tr.node != iface.node {
                    continue;
                }
                let ok = if tgt.node != NODE_NONE {
                    let tg = unsafe (*a).resolution_def(ed.target_type);
                    ext_keyed(unsafe &*a, e) && tg.module == tgt.module && tg.node == tgt.node
                } else {
                    ext_blanket(unsafe &*a, unsafe (*a).type_of(ed.target_type), unsafe &*a, m as ModuleId, e) >= 0
                };
                if ok {
                    out.push(DefId { module: m as ModuleId, node: e });
                }
            }
        }
    }

    /// The keyed conformances (`ext_keyed`) of resolved receiver `(rm, rt)` to interface `iface` by
    /// target, in module and item order, into `out`: the candidates the interface instance a call
    /// goes through chooses among (`CEmit::bind_keyed`).
    pub(package) fn keyed_confs(self: &mut Self, rm: ModuleId, rt: TypeId, iface: DefId, out: &mut Vector<DefId>) {
        out.clear();
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.p().core_module;
            it.decl = self.p().builtin_decl(unsafe y.as_data.builtin);
        } else if !unsafe (*self.p().module_ast_const(rm)).targs_of(rt, &mut it) {
            return;
        }
        if it.decl != NODE_NONE {
            self.scan_iface_confs(iface, DefId { module: it.module, node: it.decl }, out);
        }
    }

    /// The generic conformances (`ext_blanket`) to interface `iface` in the package, in module and
    /// item order, into `out`.
    pub(package) fn blanket_confs(self: &mut Self, iface: DefId, out: &mut Vector<DefId>) {
        self.scan_iface_confs(iface, DefId { module: 0, node: NODE_NONE }, out);
    }

    /// The stem of method `fnode`'s (module `m`) symbols in a keyed extend; each instance appends its
    /// arguments. A generic extend spells `[modpfx]<Interface>__<method>`, with the extend's position
    /// among the module's generic conformances to that interface past the first; another keyed
    /// extend spells as its target's method (`fn_sym`).
    pub(package) fn keyed_sym(self: &mut Self, m: ModuleId, fnode: NodeId, out: &mut String) bool {
        let ext = (self.owner_of(m, fnode) >> 32) as NodeId;
        let a = self.p().module_ast_const(m);
        let ed = unsafe (*a).ext(ext).extend_def;
        let pat = unsafe (*a).type_of(ed.target_type);
        if ext_blanket(unsafe &*a, pat, unsafe &*a, m, ext) < 0 {
            let outer = self.pat_params;
            self.pat_params = true;
            let ok = self.fn_sym(m, fnode, self.method_target(m, fnode), out);
            self.pat_params = outer;
            return ok;
        }
        let tr = unsafe (*a).resolution_def(ed.interface_type);
        if tr.node == NODE_NONE {
            return false;
        }
        self.modpfx(m, out);
        let ia = self.p().module_ast_const(tr.module);
        self.ident(tr.module, unsafe (*ia).at_const(unsafe (*ia).ext_name(tr.node)).as_data.name.text, out);
        let mut ord: u32 = 0;
        let x = self.p().idx();
        for i in x.mod_exts[m as usize]..x.mod_exts[m as usize + 1] {
            let e = x.exts[i as usize];
            if e == ext {
                break;
            }
            let ee = unsafe (*a).ext(e).extend_def;
            let ep = unsafe (*a).type_of(ee.target_type);
            let er = if ee.interface_type != NODE_NONE {
                unsafe (*a).resolution_def(ee.interface_type)
            } else {
                DefId { module: 0, node: NODE_NONE }
            };
            if er.module == tr.module && er.node == tr.node && ext_blanket(unsafe &*a, ep, unsafe &*a, m, e) >= 0 {
                ord += 1;
            }
        }
        if ord != 0 {
            out.push_str("__");
            out.push_str(format("{}", ord).as_str());
        }
        out.push_str("__");
        self.ident(m, unsafe (*a).at_const(unsafe (*a).ext_name(fnode)).as_data.name.text, out);
        return true;
    }

    /// The C symbol of const/static item `cnode` (module `m`): top-level items spell their qualified
    /// name, associated consts `<m prefix><Target>__<NAME>`; module `m` defines both.
    pub(package) fn const_sym(self: &mut Self, m: ModuleId, cnode: NodeId, out: &mut String) bool {
        let a = self.p().module_ast_const(m);
        // An extern block constant's `@import` names the C macro its check reads, not its symbol.
        let own = unsafe (*a).at_const(cnode).kind == NodeKind::NODE_CONST && unsafe (*a).at_const(cnode).as_data.const_def.c_macro;
        let ext = unsafe (*a).at_const(cnode).kind == NodeKind::NODE_CONST && unsafe (*a).at_const(cnode).as_data.const_def.is_extern;
        let st = out.len();
        if !own && self.sym_override(m, cnode, out) {
            if ext {
                x_alias(self.p(), DefId { module: m, node: cnode }, out, st);
            }
            return true;
        }
        if ext {
            // An extern-block static binds the C symbol the header declares.
            self.c_ident(
                m,
                unsafe (*a).at_const(unsafe (*a).at_const(cnode).as_data.const_def.name).as_data.name.text,
                out,
            );
            x_alias(self.p(), DefId { module: m, node: cnode }, out, st);
            return true;
        }
        let tgt = self.method_target(m, cnode);
        if tgt.node == NODE_NONE {
            self.qualified(m, unsafe (*a).at_const(cnode).as_data.const_def.name, out);
            let cd = unsafe (*a).at_const(cnode).as_data.const_def;
            if cd.is_local || cd.c_macro {
                // Another body may declare a constant of the same name; an extern block's constant
                // has the header's name, which C defines.
                out.push_str("__l");
                if !gitems::stable_name(self.p(), m, cnode, out) {
                    out.push_u64(cnode);
                }
            }
            return true;
        }
        // The declaring module prefixes the symbol and owns its definition (the spelling records
        // the edge to it).
        self.modpfx(m, out);
        let bb = self.p().builtin_of_decl(tgt.module, tgt.node);
        if bb >= 0 {
            out.push_str(bt_name(bb as BuiltinType));
        } else if !self.spec_inst_name(m, cnode, tgt, out) {
            // A specialized extend (`extend P<u8>`) names its instance, as its methods do: disjoint
            // extends may each define the constant.
            let dn = unsafe (*self.p().module_ast_const(tgt.module)).at_const(tgt.node);
            let nm = if dn.kind == NodeKind::NODE_TYPE_ALIAS {
                dn.as_data.type_alias.name
            } else {
                unsafe (*self.p().module_ast_const(tgt.module)).ext_name(tgt.node)
            };
            self.ident(tgt.module, unsafe (*self.p().module_ast_const(tgt.module)).at_const(nm).as_data.name.text, out);
        }
        out.push_str("__");
        self.ident(m, unsafe (*a).at_const(unsafe (*a).at_const(cnode).as_data.const_def.name).as_data.name.text, out);
        return true;
    }

    /// The C symbol of the method named `mname` extending resolved aggregate `(rm, rt)`, when one
    /// exists: instance receivers spell `<InstName>__<m>`, concrete ones the frozen fn symbol.
    pub(package) fn method_by_name(self: &mut Self, rm: ModuleId, rt: TypeId, mname: str, out: &mut String) bool {
        let mut tg = DefId { module: 0, node: NODE_NONE };
        let md = self.find_method(rm, rt, mname, &mut tg);
        self.last_method_def = md;
        if md.node == NODE_NONE {
            return false;
        }
        let mut it = TyInstance {};
        // A generic extend's method emits per receiver instance; a concrete extend's has its own symbol.
        if self.in_generic_extend(md.module, md.node) && unsafe (*self.p().module_ast_const(rm)).targs_of(rt, &mut it) {
            if !self.inst_name(rm, &it, out) {
                return false;
            }
            // The instance body's prototype lives in the method's module.
            self.mark_used(md.module);
            return self.inst_method(md, out);
        }
        return self.fn_sym(md.module, md.node, tg, out);
    }

    /// `__<method>` of method `md` on an instance receiver, then, for a conformance method whose name
    /// several methods of its target share, the conformance's interface with its arguments as
    /// patterns (`iface_suffix` under `pat_params`): two conformances of one instance (`Vec as Mul`,
    /// `Vec as Mul<T>`) spell two symbols, and a call and the instance body spell the same one.
    pub(package) fn inst_method(self: &mut Self, md: DefId, out: &mut String) bool {
        out.push_str("__");
        let a = self.p().module_ast_const(md.module);
        self.ident(md.module, unsafe (*a).at_const(unsafe (*a).ext_name(md.node)).as_data.name.text, out);
        let outer = self.pat_params;
        self.pat_params = true;
        let ok = self.iface_suffix(md.module, md.node, out);
        self.pat_params = outer;
        return ok;
    }

    /// `method_by_name` restricted to the methods extend `ext` of module `em` itself defines: the
    /// method a chosen conformance provides when several conformances define `mname`.
    pub(package) fn method_in_ext(
        self: &mut Self,
        rm: ModuleId,
        rt: TypeId,
        em: ModuleId,
        ext: NodeId,
        mname: str,
        out: &mut String,
    ) bool {
        let ea = self.p().module_ast_const(em);
        let esrc = self.p().modules.at(em as usize).source.as_str();
        let ms = unsafe (*ea).ext(ext).extend_def.items;
        let mut md = DefId { module: 0, node: NODE_NONE };
        for j in 0..ms.len {
            let mid = unsafe (*ea).list(ms)[j as usize];
            let mn = unsafe (*ea).at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let s2 = unsafe (*ea).at_const(unsafe (*ea).ext_name(mid)).as_data.name.text;
            if esrc.slice(s2.start as usize, s2.end as usize) == mname {
                md = DefId { module: em, node: mid };
                break;
            }
        }
        if md.node == NODE_NONE {
            return false;
        }
        self.last_method_def = md;
        let mut it = TyInstance {};
        // A generic extend's method emits per receiver instance; a concrete extend's has its own symbol.
        if unsafe (*ea).ext(ext).extend_def.generics.len != 0 && unsafe (*self.p().module_ast_const(rm)).targs_of(
            rt,
            &mut it,
        ) {
            if !self.inst_name(rm, &it, out) {
                return false;
            }
            self.mark_used(md.module);
            return self.inst_method(md, out);
        }
        let tg = self.ext_target(em, ext);
        return self.fn_sym(md.module, md.node, tg, out);
    }

    /// The method named `mname` extending resolved aggregate `(rm, rt)` (node NONE when none), and
    /// in `tg` the declaration its extend targets. Spells nothing, so a query that only asks whether
    /// the method exists records no use edge and no aggregate request.
    pub(package) fn find_method(self: &mut Self, rm: ModuleId, rt: TypeId, mname: str, tg: &mut DefId) DefId {
        if self.rec_on {
            self.mlog.push(fnv(mname));
        }
        let none = DefId { module: 0, node: NODE_NONE };
        let a = self.p().module_ast_const(rm);
        let y = *unsafe (*a).type_at(rt);
        let mut dm = y.module;
        let mut dd = NODE_NONE;
        let mut it = TyInstance { module: 0, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dd = y.as_data.decl;
        } else if unsafe (*a).targs_of(rt, &mut it) {
            dm = it.module;
            dd = it.decl;
        }
        if dd == NODE_NONE && y.kind != TypeKind::TYPE_BUILTIN {
            return none;
        }
        let mut miss_key = if dd == NODE_NONE {
            1u64 << 63 | (unsafe y.as_data.builtin) as u64
        } else {
            dm as u64 << 32 | dd as u64
        };
        for i in 0..mname.len() {
            miss_key = (miss_key ^ mname.byte_at(i) as u64).wrapping_mul(1099511628211u64);
        }
        miss_key = skey_mix(0, miss_key);
        if self.miss_memo.contains(&miss_key) {
            return none;
        }
        if dd == NODE_NONE {
            // Builtin receivers: their extends usually live in the prelude, but any module
            // may extend a builtin (std::parallel's AtomicOps conformances do).
            let bt = DefId { module: self.p().core_module, node: self.p().builtin_decl(unsafe y.as_data.builtin) };
            let et = unsafe &*self.ext_tabs();
            let mut r = Mangler::ext_first(et, bt);
            while r != EXT_END {
                let row = *et.ext_rows.at(r as usize);
                r = *et.ext_next.at(r as usize);
                let em2 = (row >> 32) as ModuleId;
                let mid2 = self.ext_method(em2, row as NodeId, mname);
                if mid2 != NODE_NONE {
                    *tg = bt;
                    return DefId { module: em2, node: mid2 };
                }
            }
            self.miss_memo.insert(miss_key);
            return none;
        }
        // Extends may live in ANY module (a downstream module extending a foreign type): the
        // decl's own module first (the overwhelmingly common case), then the rest. An extend whose
        // target this instance does not match is skipped, and then a miss is not memoized.
        let mut skipped = false;
        let d = DefId { module: dm, node: dd };
        let et = unsafe &*self.ext_tabs();
        for pass in 0..2 {
            let mut r = Mangler::ext_first(et, d);
            while r != EXT_END {
                let row = *et.ext_rows.at(r as usize);
                r = *et.ext_next.at(r as usize);
                let em2 = (row >> 32) as ModuleId;
                if em2 == dm != (pass == 0) {
                    continue;
                }
                let mid = self.ext_method(em2, row as NodeId, mname);
                if mid == NODE_NONE {
                    continue;
                }
                if it.decl != NODE_NONE && !self.ext_applies_inst(em2, row as NodeId, rm, &it) {
                    skipped = true;
                    continue;
                }
                *tg = d;
                return DefId { module: em2, node: mid };
            }
        }
        if !skipped {
            self.miss_memo.insert(miss_key);
        }
        return none;
    }

    // The mangler whose extend rows this one reads (`base`, else itself, its rows built).
    fn ext_tabs(self: &mut Self) *const Mangler {
        if self.base != null {
            return self.base;
        }
        self.ext_build();
        return self;
    }

    // The first `ext_rows` row of `t` (`ext_tabs`) whose extend targets `d` (EXT_END = none); `ext_next`
    // chains the rest.
    fn ext_first(t: &Mangler, d: DefId) u32 {
        return switch t.ext_head.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => EXT_END,
        };
    }

    // The extend rows from the package's extend list, once.
    fn ext_build(self: &mut Self) {
        if !self.ext_built {
            self.ext_built = true;
            let idx = self.p().idx();
            let mut keys = Vector::<u64>::with_capacity(idx.exts.len());
            self.ext_rows.reserve(idx.exts.len());
            for m in 0..self.p().modules.len() {
                for k in (*idx.mod_exts.at(m)) as usize..(*idx.mod_exts.at(m + 1)) as usize {
                    let e = *idx.exts.at(k);
                    let t = self.ext_target(m as ModuleId, e);
                    if t.node != NODE_NONE {
                        self.ext_rows.push(m as u64 << 32 | e as u64);
                        keys.push(skey_mix(0, t.module as u64 << 32 | t.node as u64));
                    }
                }
            }
            // Chain the rows per target back to front, so each chain lists its rows in module order,
            // then item order.
            self.ext_next.resize_default(self.ext_rows.len());
            let mut x = self.ext_rows.len();
            while x > 0 {
                x -= 1;
                let key = *keys.at(x);
                let next = switch self.ext_head.get(&key) {
                    Some(v) => *v,
                    None => EXT_END,
                };
                self.ext_next.set(x, next);
                self.ext_head.insert(key, x as u32);
            }
        }
    }

    // The function named `mname` in extend `ext` of module `em`, or NODE_NONE.
    fn ext_method(self: &Self, em: ModuleId, ext: NodeId, mname: str) NodeId {
        let da = self.p().module_ast_const(em);
        let src = self.p().modules.at(em as usize).source.as_str();
        let ms = unsafe (*da).ext(ext).extend_def.items;
        for j in 0..ms.len {
            let mid = unsafe (*da).list(ms)[j as usize];
            let mn = unsafe (*da).at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let sp = unsafe (*da).at_const(unsafe (*da).ext_name(mid)).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == mname {
                return mid;
            }
        }
        return NODE_NONE;
    }

    /// The extend conforming resolved aggregate `(rm, rt)` to interface `iface` that applies to it,
    /// with its module in `em`; NODE_NONE when none does.
    pub(package) fn conform_ext(self: &mut Self, rm: ModuleId, rt: TypeId, iface: DefId, em: &mut ModuleId) NodeId {
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            // A builtin's conformances target its core declaration.
            it.module = self.p().core_module;
            it.decl = self.p().builtin_decl(unsafe y.as_data.builtin);
        } else if !unsafe (*self.p().module_ast_const(rm)).targs_of(rt, &mut it) {
            return NODE_NONE;
        }
        let key = skey_mix(
            skey_mix(0, it.module as u64 << 32 | it.decl as u64),
            iface.module as u64 << 32 | iface.node as u64,
        );
        switch self.conf_memo.get(&key) {
            Some(v) => {
                let nd = (*v) as NodeId;
                if nd != NODE_NONE {
                    *em = (*v >> 32) as ModuleId;
                }
                return nd;
            },
            None => {},
        }
        let et = self.ext_tabs();
        let mut r = Mangler::ext_first(unsafe &*et, DefId { module: it.module, node: it.decl });
        let mut any_iface = false;
        while r != EXT_END {
            let row = *unsafe (*et).ext_rows.at(r as usize);
            r = *unsafe (*et).ext_next.at(r as usize);
            let xm = (row >> 32) as ModuleId;
            let iid = row as NodeId;
            let da = self.p().module_ast_const(xm);
            let ed = unsafe (*da).ext(iid).extend_def;
            if ed.interface_type == NODE_NONE {
                continue;
            }
            let ir = unsafe (*da).resolution_def(ed.interface_type);
            if ir.module != iface.module || ir.node != iface.node {
                continue;
            }
            any_iface = true;
            let pat = unsafe (*da).type_of(ed.target_type);
            let identity = ext_is_identity(unsafe &*da, pat, unsafe &*da, xm, iid);
            if !identity && (it.n == 0 || !self.ext_applies_inst(xm, iid, rm, &it)) {
                continue;
            }
            // Of conformances that apply to the instance, the one whose bounds hold
            // (`V<T: Int, N>` is not `V<bool, 2>`'s); only a bound-free one answers every instance.
            let mut bounded = false;
            for g in 0..ed.generics.len {
                bounded = bounded || unsafe (*da).ext(unsafe (*da).list(ed.generics)[g as usize]).generic_param.bounds.len != 0;
            }
            if bounded {
                let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
                let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
                let mut ln: u32 = 0;
                if it.n != 0 && ed.generics.len <= 8 && self.p().ext_solve(
                    xm,
                    iid,
                    rm,
                    &it,
                    &mut lp[0],
                    &mut la[0],
                    &mut ln,
                ) && !self.p().ext_bounds_concrete(xm, iid, &lp[0], &la[0], ln, rm, 0) {
                    continue;
                }
            } else if identity {
                self.conf_memo.insert(key, xm as u64 << 32 | iid as u64);
            }
            *em = xm;
            return iid;
        }
        if !any_iface || it.n == 0 {
            self.conf_memo.insert(key, NODE_NONE);
        }
        return NODE_NONE;
    }

    /// Whether extend `ext` of module `em` applies to instance `it` (arguments in pool `rm`, resolved
    /// through the substitution stack): every argument its target constrains matches (`xarg_of`).
    pub(package) fn ext_applies_inst(self: &mut Self, em: ModuleId, ext: NodeId, rm: ModuleId, it: &TyInstance) bool {
        let ea = self.p().module_ast_const(em);
        let pat = unsafe (*ea).type_of(unsafe (*ea).ext(ext).extend_def.target_type);
        if ext_is_identity(unsafe &*ea, pat, unsafe &*ea, em, ext) {
            return true;
        }
        let mut pi = TyInstance {};
        let _ = unsafe (*ea).targs_of(pat, &mut pi);
        let gens = unsafe (*ea).ext(ext).extend_def.generics;
        let np = ext_arity(unsafe &*ea, ext, pi.n);
        if np > it.n {
            return false;
        }
        for j in 0..np {
            let pj = unsafe pi.args[j as usize];
            let x = xarg_of(unsafe &*ea, pj, unsafe &*ea, em, gens);
            if x.kind == XA_FIXED {
                let mut g = TYPE_NONE;
                if !self.ground(rm, unsafe it.args[j as usize], rm, &mut g) || g != pj {
                    return false;
                }
            } else if x.kind == XA_FORM {
                let mut v: i64 = 0;
                let mut vbt = BuiltinType::BT_COUNT;
                let mut q = i128::zero();
                let bt = self.p().const_param_bt(em, unsafe (*ea).list(gens)[x.par as usize]);
                if !self.fold_cval_at(rm, unsafe it.args[j as usize], &mut v, &mut vbt, self.subs.len()) || !xarg_solve(
                    &x,
                    cval_exact(v, vbt),
                    bt,
                    lay::target_for(self.p().arch).ptr == 4,
                    &mut q,
                ) {
                    return false;
                }
            } else if x.kind != XA_PARAM {
                return false;
            }
        }
        return true;
    }

    /// The `free` method the first extend of declaration `(dm, dd)` in its own module that has one
    /// defines, or NODE_NONE; `ext` receives that extend.
    pub(package) fn free_method(self: &mut Self, dm: ModuleId, dd: NodeId, ext: &mut NodeId) NodeId {
        let key = skey_mix(0, dm as u64 << 32 | dd as u64);
        switch self.free_memo.get(&key) {
            Some(v) => {
                *ext = (*v >> 32) as NodeId;
                return (*v & 0xFFFFFFFFu64) as NodeId;
            },
            None => {},
        }
        let mid = self.free_method_scan(dm, dd, ext);
        self.free_memo.insert(key, (*ext) as u64 << 32 | mid as u64);
        return mid;
    }

    fn free_method_scan(self: &Self, dm: ModuleId, dd: NodeId, ext: &mut NodeId) NodeId {
        *ext = NODE_NONE;
        let mut mid = NODE_NONE;
        let _ = self.scan_extend_methods(dm, dm, dd, "free", true, ext, &mut mid);
        return mid;
    }

    /// The destructor call target for resolved aggregate type `(rm, rt)`: the user `free` method
    /// when one extends the declaration and `user` is set, else the derived per-TU glue
    /// `<name>__free__d`. The caller clears `user` for an instance the `free` extend's bounds do
    /// not cover.
    pub(package) fn free_target(self: &mut Self, rm: ModuleId, rt: TypeId, user: bool, out: &mut String) bool {
        let a = self.p().module_ast_const(rm);
        let y = *unsafe (*a).type_at(rt);
        if y.kind == TypeKind::TYPE_FUNCTION {
            // A closure dropped without ever being called: no user `free` can extend a closure, so
            // its destructor is always the derived env glue (which frees the owning captures).
            let cf = unsafe (*self.p().module_ast_const(y.module)).closure_fact(y.as_data.decl);
            if cf == null || !unsafe (&*cf).is_closure {
                return false;
            }
            if !self.type_m(rm, rt, out) {
                return false;
            }
            out.push_str("__free__d");
            self.mark_used(y.module);
            return true;
        }
        let mut dm = y.module;
        let mut dd = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dd = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *unsafe (*a).instance(y.as_data.inst);
            dm = it.module;
            dd = it.decl;
        }
        if dd == NODE_NONE {
            return false;
        }
        let mut ext = NODE_NONE;
        let mid = if user {
            self.free_method(dm, dd, &mut ext)
        } else {
            NODE_NONE
        };
        if mid != NODE_NONE {
            if y.kind == TypeKind::TYPE_INSTANCE {
                let it2 = *unsafe (*a).instance(y.as_data.inst);
                if !self.inst_name(rm, &it2, out) {
                    return false;
                }
                out.push_str("__free");
                self.mark_used(dm);
                return true;
            }
            return self.fn_sym(dm, mid, DefId { module: dm, node: dd }, out);
        }
        if !self.type_m(rm, rt, out) {
            return false;
        }
        out.push_str("__free__d");
        self.mark_used(dm);
        return true;
    }

    /// The C constant naming variant `variant` of enum `decl` in module `m`: RAW source spans
    /// (deliberately no keyword suffix, unlike the enum's own typedef name), suffixed with one `_`
    /// when the joined name is a standard-header macro (`EXIT` + `SUCCESS`); extern enums use the
    /// header's bare variant constant.
    pub(package) fn enum_tag(self: &mut Self, m: ModuleId, decl: NodeId, variant: NodeId, out: &mut String) {
        let a = self.p().module_ast_const(m);
        let src = self.p().modules.at(m as usize).source.as_str();
        let vs = unsafe (*a).at_const(unsafe (*a).at_const(variant).as_data.variant.name).as_data.name.text;
        if unsafe (*a).ext(decl).aggregate.is_extern {
            let st = out.len();
            out.push_str(src.slice(vs.start as usize, vs.end as usize));
            x_alias(self.p(), DefId { module: m, node: decl }, out, st);
            return;
        }
        if self.tn_on && unsafe (*a).ext(decl).aggregate.generics.len == 0 {
            // The constant is an enumerator of the enum's definition.
            let h = self.decl_key(m, decl);
            if h != 0 {
                self.need_name(h, true);
            }
        }
        let start = out.len();
        self.modpfx(m, out);
        let es = unsafe (*a).at_const(unsafe (*a).ext_name(decl)).as_data.name.text;
        let en = src.slice(es.start as usize, es.end as usize);
        out.push_str(en);
        if self.shadows(m) && escaped_stem(en, |w: str| self.shadowed(w)) {
            // The enum's typedef name took the shadow escape: its constants must not spell the prelude's.
            out.push_str("_");
        }
        out.push_str("_");
        out.push_str(src.slice(vs.start as usize, vs.end as usize));
        if escaped_stem(out.as_str().slice(start, out.len()), c_std_macro) {
            out.push_str("_");
        }
        self.lib_escape(out, start);
    }

    /// The niche (`lay::niche_kind`, `lay::niche_of`) of payload enum `(m, decl)` under the substitution
    /// stack, with its `some` and `none` variants; NO_NICHE when the enum keeps its tag.
    pub(package) fn niche(self: &Self, m: ModuleId, decl: NodeId, some: &mut NodeId, none: &mut NodeId) lay::Niche {
        let a = unsafe &*self.p().module_ast_const(m);
        if !a.niche_shape(decl, some, none) {
            return lay::NO_NICHE;
        }
        let pty = a.member_ty(unsafe a.list(a.at_const(*some).as_data.variant.payload)[0]);
        let mut rm = m;
        let mut rt = TYPE_NONE;
        if pty == TYPE_NONE || !self.resolve(m, pty, &mut rm, &mut rt) {
            return lay::NO_NICHE;
        }
        let ra = unsafe &*self.p().module_ast_const(rm);
        let k = lay::niche_kind_of(self.p(), ra, self.nd, rt);
        if k == lay::NK_BOX {
            let it = *ra.instance(ra.type_at(rt).as_data.inst);
            let mut vm = rm;
            let mut vt = TYPE_NONE;
            if !self.resolve(rm, it.args[0], &mut vm, &mut vt) || unsafe (*self.p().module_ast_const(vm)).type_at(vt).kind == TypeKind::TYPE_DYN {
                return lay::NO_NICHE;
            }
        }
        return self.niche_sub(rm, ra, k, rt);
    }

    /// `niche` for enum type `(rm, rt)`, with its declaration in `dm`/`dn`: an instance's arguments
    /// bind its declaration's parameters, read in place (no substitution push).
    pub(package) fn niche_ty(
        self: &Self,
        rm: ModuleId,
        rt: TypeId,
        dm: &mut ModuleId,
        dn: &mut NodeId,
        some: &mut NodeId,
        none: &mut NodeId,
    ) lay::Niche {
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        let mut it = TyInstance { n: 0 };
        if y.kind == TypeKind::TYPE_ENUM {
            *dm = y.module;
            *dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            it = *unsafe (*self.p().module_ast_const(rm)).instance(y.as_data.inst);
            *dm = it.module;
            *dn = it.decl;
        } else {
            return lay::NO_NICHE;
        }
        let a = unsafe &*self.p().module_ast_const(*dm);
        if !a.niche_shape(*dn, some, none) {
            return lay::NO_NICHE;
        }
        let mut pm: ModuleId = 0;
        let mut pt = TYPE_NONE;
        if !self.inst_arg(
            *dm,
            *dn,
            &it,
            rm,
            a.member_ty(unsafe a.list(a.at_const(*some).as_data.variant.payload)[0]),
            &mut pm,
            &mut pt,
        ) {
            return lay::NO_NICHE;
        }
        let pa = unsafe &*self.p().module_ast_const(pm);
        let k = lay::niche_kind_of(self.p(), pa, self.nd, pt);
        if k == lay::NK_BOX {
            let bi = *pa.instance(pa.type_at(pt).as_data.inst);
            let mut vm: ModuleId = 0;
            let mut vt = TYPE_NONE;
            // A box written in the declaration names its parameters; one from an argument is resolved.
            let ok = if pm == *dm {
                self.inst_arg(*dm, *dn, &it, rm, bi.args[0], &mut vm, &mut vt)
            } else {
                self.resolve(pm, bi.args[0], &mut vm, &mut vt)
            };
            if !ok || unsafe (*self.p().module_ast_const(vm)).type_at(vt).kind == TypeKind::TYPE_DYN {
                return lay::NO_NICHE;
            }
        }
        return self.niche_sub(pm, pa, k, pt);
    }

    // Member type `t` (pool `dm`) of declaration `(dm, dn)` in its instance `it` (types of `am`;
    // `it.n` 0: no instance), resolved: a parameter of the declaration reads its argument.
    fn inst_arg(
        self: &Self,
        dm: ModuleId,
        dn: NodeId,
        it: &TyInstance,
        am: ModuleId,
        t: TypeId,
        rm: &mut ModuleId,
        rt: &mut TypeId,
    ) bool {
        if t == TYPE_NONE {
            return false;
        }
        let a = unsafe &*self.p().module_ast_const(dm);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC && y.module == dm {
            let gens = a.ext(dn).aggregate.generics;
            for i in 0..gens.len {
                if i as u8 >= it.n {
                    break;
                }
                if unsafe a.list(gens)[i as usize] == y.as_data.decl {
                    return self.resolve(am, unsafe it.args[i as usize], rm, rt);
                }
            }
        }
        return self.resolve(dm, t, rm, rt);
    }

    /// Whether a value of `(m, t)` holds a `Secret` or reaches one through a reference, pointer, slice,
    /// array, field or variant payload: a function that takes it may read a secret.
    pub(package) fn holds_secret(self: &mut Self, m: ModuleId, t: TypeId) bool {
        if self.secret.node == NODE_NONE {
            return false;
        }
        let mut seen = Set::<u64>::new();
        return self.reaches_secret(m, t, &mut seen, 0);
    }

    /// Whether a parameter of function `node` of module `m` holds a `Secret` (`holds_secret`): a C function
    /// that takes one may read the secret (`lir::ct`).
    pub(package) fn takes_secret(self: &mut Self, m: ModuleId, node: NodeId) bool {
        if self.secret.node == NODE_NONE {
            return false;
        }
        let a = unsafe &*self.p().module_ast_const(m);
        let ps = a.ext(node).function.params;
        for i in 0..ps.len {
            let t = a.type_of(a.at_const(unsafe a.list(ps)[i as usize]).as_data.parameter.ty);
            if t != TYPE_NONE && self.holds_secret(m, t) {
                return true;
            }
        }
        return false;
    }

    /// Whether a value of `(m, t)` is or holds a `dyn` value, or reaches one through a reference, pointer,
    /// slice, array, field, variant payload, a function type's parameters and results or a closure's
    /// captures (a generic parameter left counts as one): code built apart
    /// that it crosses to through a C boundary may call through the value's table (`lir::ir::DYN_OUT`).
    pub(package) fn reaches_dyn(self: &mut Self, m: ModuleId, t: TypeId) bool {
        if self.subs.len() == 0 {
            let key = m as u64 << 32 | t as u64;
            switch self.dyn_memo.get(&key) {
                Some(v) => {
                    return *v;
                },
                None => {},
            }
            let mut seen = replace(&mut self.dyn_seen, Set::<u64>::new());
            seen.clear();
            let r = self.dyn_in(m, t, &mut seen, 0);
            self.dyn_seen = seen;
            self.dyn_memo.insert(key, r);
            return r;
        }
        let mut seen = replace(&mut self.dyn_seen, Set::<u64>::new());
        seen.clear();
        let r = self.dyn_in(m, t, &mut seen, 0);
        self.dyn_seen = seen;
        return r;
    }

    /// Whether a parameter or result of function `node` of module `m` reaches a `dyn` value (`reaches_dyn`).
    pub(package) fn sig_reaches_dyn(self: &mut Self, m: ModuleId, node: NodeId) bool {
        let a = unsafe &*self.p().module_ast_const(m);
        let mut ps = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        let _ = a.sig_lists(node, &mut ps, &mut rs);
        for k in 0..2u32 {
            let l = ast::pick(k == 0, ps, rs);
            for i in 0..l.len {
                let id = unsafe a.list(l)[i as usize];
                let n = a.at_const(id);
                let t = if n.kind == NodeKind::NODE_PARAMETER {
                    a.type_of(n.as_data.parameter.ty)
                } else {
                    a.type_of(id)
                };
                if t != TYPE_NONE && self.reaches_dyn(m, t) {
                    return true;
                }
            }
        }
        return false;
    }

    // Shared recursive type reachability walk under the substitution stack:
    // mode 0: dyn / generic (`dyn_in`), mode 1: `Secret` (`reaches_secret`), mode 2: `Box` (`holds_box`).
    fn reaches_kind(self: &mut Self, m: ModuleId, t: TypeId, seen: *mut Set<u64>, depth: u32, mode: u8) bool {
        let mut rm = m;
        let mut rt = t;
        let limit: u32 = if mode == 2 {
            64
        } else {
            32
        };
        if depth > limit {
            return mode != 2;
        }
        if t == TYPE_NONE || !self.resolve(m, t, &mut rm, &mut rt) {
            return false;
        }
        let ra = unsafe &*self.p().module_ast_const(rm);
        let y = *ra.type_at(rt);
        if mode == 0 && (y.kind == TypeKind::TYPE_DYN || y.kind == TypeKind::TYPE_GENERIC) {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY || mode != 2 && (y.kind == TypeKind::TYPE_SLICE || y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE) {
            let elem = if y.kind == TypeKind::TYPE_ARRAY && mode == 2 {
                y.as_data.arr.elem
            } else {
                y.as_data.elem
            };
            return self.reaches_kind(rm, elem, seen, depth + 1, mode);
        }
        if mode == 0 && y.kind == TypeKind::TYPE_FUNCTION {
            let sm = pick(y.fn_sig(), rm, y.module);
            let fa = self.p().module_ast_const(sm);
            let cf = unsafe (*fa).closure_fact(y.as_data.decl);
            let cn = self.push_closure_subs(rm, &y);
            let mut hit = false;
            for k in 0..2u32 {
                if hit {
                    break;
                }
                for i in 0..sig_len(fa, &y, cf, k == 1) {
                    if self.reaches_kind(sm, sig_ty(fa, &y, cf, k == 1, i), seen, depth + 1, mode) {
                        hit = true;
                        break;
                    }
                }
            }
            if !hit && !y.fn_sig() && cf != null {
                for i in 0..unsafe (*cf).ncaps {
                    if self.reaches_kind(sm, unsafe (*fa).caps_of(cf)[i as usize].ty, seen, depth + 1, mode) {
                        hit = true;
                        break;
                    }
                }
            }
            if cn != 0 {
                self.pop_subs(cn);
            }
            return hit;
        }
        let mut it = TyInstance { n: 0 };
        let mut dm: ModuleId = 0;
        let mut dn = NODE_NONE;
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dm = y.module;
            dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            it = *ra.instance(y.as_data.inst);
            if mode == 1 && it.module == self.secret.mid && it.decl == self.secret.node {
                return true;
            }
            if mode == 2 && it.module == self.ph_box.mid && it.decl == self.ph_box.node {
                return true;
            }
            dm = it.module;
            dn = it.decl;
        } else {
            return false;
        }
        if seen != null {
            let key = rm as u64 << 32 | rt as u64;
            if unsafe (*seen).contains(&key) {
                return false;
            }
            unsafe (*seen).insert(key);
        }
        let da = unsafe &*self.p().module_ast_const(dm);
        let n = da.at_const(dn);
        if n.kind != NodeKind::NODE_STRUCT && n.kind != NodeKind::NODE_ENUM || mode == 2 && n.kind == NodeKind::NODE_STRUCT && unsafe da.ext(
            dn,
        ).aggregate.is_union {
            return false;
        }
        let mut nb: usize = 0;
        if it.n != 0 {
            nb = self.push_generics(dm, da.ext(dn).aggregate.generics, rm, &it);
        }
        let is_tuple = unsafe da.ext(dn).aggregate.is_tuple;
        let ms = da.ext(dn).aggregate.members;
        let mut hit = false;
        for i in 0..ms.len {
            let mid = unsafe da.list(ms)[i as usize];
            let mk = da.at_const(mid).kind;
            if n.kind == NodeKind::NODE_STRUCT && (mk == NodeKind::NODE_FIELD || is_tuple) {
                if self.reaches_kind(dm, da.member_ty(mid), seen, depth + 1, mode) {
                    hit = true;
                    break;
                }
            } else if n.kind == NodeKind::NODE_ENUM && mk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    if self.reaches_kind(dm, da.member_ty(unsafe da.list(pl)[j as usize]), seen, depth + 1, mode) {
                        hit = true;
                        break;
                    }
                }
                if hit {
                    break;
                }
            }
        }
        self.pop_subs(nb);
        return hit;
    }

    fn dyn_in(self: &mut Self, m: ModuleId, t: TypeId, seen: &mut Set<u64>, depth: u32) bool {
        return self.reaches_kind(m, t, seen, depth, 0);
    }

    fn reaches_secret(self: &mut Self, m: ModuleId, t: TypeId, seen: &mut Set<u64>, depth: u32) bool {
        return self.reaches_kind(m, t, seen, depth, 1);
    }

    /// Whether a value of `t` (pool `m`) holds a std `Box` in its own bytes under the substitution
    /// stack: it is one, or a field, tuple member, array element or variant payload holds one by
    /// value (the checker's `tc_holds_box` for a concrete type). Such a value has no all-zero form.
    pub(package) fn holds_box(self: &mut Self, m: ModuleId, t: TypeId, depth: u32) bool {
        return self.reaches_kind(m, t, null, depth, 2);
    }

    /// The C member path from a value of niche enum `(m, decl)` to its niche word, after `sep` (`.` or
    /// `->`): `payload.<some>.<member>`, then the box's pointer field for NK_BOX or the view's length for
    /// NK_VIEW; a `bool`'s byte (NK_BOOL) is the union's `__sc_niche`, which holds 2 as well.
    pub(package) fn niche_path(self: &mut Self, m: ModuleId, some: NodeId, k: lay::Niche, sep: str, out: &mut String) {
        let kind = k.kind;
        let a = unsafe &*self.p().module_ast_const(m);
        let vd = unsafe a.at_const(some).as_data.variant;
        out.push_str(sep);
        out.push_str("payload.");
        if kind == lay::NK_BOOL {
            out.push_str("__sc_niche");
            return;
        }
        self.ident(m, a.at_const(vd.name).as_data.name.text, out);
        let pid = unsafe a.list(vd.payload)[0];
        if vd.struct_payload && a.at_const(pid).kind == NodeKind::NODE_FIELD {
            out.push_str(".");
            self.ident(m, a.at_const(a.at_const(pid).as_data.field.name).as_data.name.text, out);
        } else {
            out.push_str("._0");
        }
        if kind == lay::NK_TAG {
            out.push_str(".tag");
            return;
        }
        if kind == lay::NK_NEST {
            // The payload enum's own niche word.
            let (mut im, mut idn, mut is, mut inn) = (k.pm, NODE_NONE, NODE_NONE, NODE_NONE);
            let inner = self.niche_ty(k.pm, k.pt, &mut im, &mut idn, &mut is, &mut inn);
            self.niche_path(im, is, inner, ".", out);
            return;
        }
        if kind == lay::NK_VIEW {
            // `str`, `Slice` and `SliceMut` name their length `len`, their second field.
            let sa = unsafe &*self.p().module_ast_const(self.nd.strd.mid);
            let ms = sa.ext(self.nd.strd.node).aggregate.members;
            let mut n: u32 = 0;
            for i in 0..ms.len {
                let fid = unsafe sa.list(ms)[i as usize];
                if sa.at_const(fid).kind == NodeKind::NODE_FIELD {
                    n += 1;
                    if n == 2 {
                        out.push_str(".");
                        self.field_ident(self.nd.strd.mid, fid, out);
                        return;
                    }
                }
            }
            return;
        }
        if kind != lay::NK_BOX {
            return;
        }
        let ba = unsafe &*self.p().module_ast_const(self.ph_box.mid);
        let ms = ba.ext(self.ph_box.node).aggregate.members;
        for i in 0..ms.len {
            let fid = unsafe ba.list(ms)[i as usize];
            if ba.at_const(fid).kind == NodeKind::NODE_FIELD {
                out.push_str(".");
                self.field_ident(self.ph_box.mid, fid, out);
                return;
            }
        }
    }

    /// `(<v><path> != <none value> ? <some> : <none>)`: the discriminant of value `v` of niche enum
    /// `(m, decl)` (niche `k`; `arrow`: `v` points at the value).
    pub(package) fn niche_discr(
        self: &mut Self,
        m: ModuleId,
        decl: NodeId,
        some: NodeId,
        none: NodeId,
        k: lay::Niche,
        v: str,
        arrow: bool,
        out: &mut String,
    ) {
        out.push_str("(");
        out.push_str(v);
        self.niche_path(m, some, k, if_s(arrow, "->", "."), out);
        out.push_str(" != ");
        niche_none(k, out);
        out.push_str(" ? ");
        self.enum_tag(m, decl, some, out);
        out.push_str(" : ");
        self.enum_tag(m, decl, none, out);
        out.push_str(")");
    }

    // `<base><sep><decl>` where the separator is empty for an empty or `[`-leading declarator.
    fn join_decl(self: &mut Self, base: str, decl: str, out: &mut String) {
        out.push_str(base);
        if decl.len() != 0 && decl.byte_at(0) != b'[' {
            out.push_str(" ");
        }
        out.push_str(decl);
    }

    /// The full C declarator `<type> <decl>` of pool type `(pm, t)`, including east-const on pointer-to-pointer and array/function spirals. False when
    /// `t` needs an unfrozen family (dyn value types, non-capturing fn pointers).
    /// The closure-env field of capture `k`, named `name`, of type `t`: a capture the body mutates or
    /// borrows (`caps`) is a pointer to the captured binding, `const` when borrowed. Only owning
    /// aggregates (and arrays of them) are borrowed: the `const` qualifies the pointee, which may be
    /// a non-`mut` (C `const`) binding.
    pub(package) fn env_field(
        self: &mut Self,
        pm: ModuleId,
        t: TypeId,
        name: str,
        caps: &ClosureFact,
        k: u32,
        out: &mut String,
    ) bool {
        let by_ptr = ((caps.mut_caps | caps.ref_caps) >> k as u64 & 1u64) != 0;
        if (caps.ref_caps >> k as u64 & 1u64) != 0 {
            out.push_str("const ");
        }
        let mut nm = String::from_str(if_s(by_ptr, "(*", ""));
        nm.push_str(name);
        nm.push_str(if_s(by_ptr, ")", ""));
        return self.ctype(pm, t, &nm, out);
    }

    pub(package) fn ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        self.type_depth += 1;
        let r = self.ctype_i(pm, t, decl, out);
        self.type_depth -= 1;
        return r;
    }

    /// `ctype` of a parameter. A fixed-array value parameter is a pointer to the caller's array in C and
    /// the callee never writes through it (every one copies on entry), so its elements are `const`: a
    /// `const` array (a field read through `&T`) then passes without a cast. Every spelling of one
    /// signature (definition, prototype, function value, vtable slot, thunk) must use this, as C
    /// treats `T *` and `const T *` parameters as distinct function types. A call casts a nested
    /// array argument to `T const (*)[M]` (ISO C before C23 under `-Wpedantic`).
    pub(package) fn param_ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let mut rm = pm;
        let mut rt = t;
        let res = self.resolve(pm, t, &mut rm, &mut rt);
        if self.c128_decl(ast::pick(res, rm, pm), ast::pick(res, rt, t), decl, out) {
            return true;
        }
        if res && unsafe (*self.p().module_ast_const(rm)).type_at(rt).kind == TypeKind::TYPE_ARRAY {
            self.arr_const = true;
        }
        let ok = self.ctype(pm, t, decl, out);
        self.arr_const = false;
        return ok;
    }

    /// `ctype` of a function's result: as `param_ctype`, every spelling of one signature uses it.
    pub(package) fn ret_ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let mut rm = pm;
        let mut rt = t;
        let res = self.resolve(pm, t, &mut rm, &mut rt);
        return self.c128_decl(ast::pick(res, rm, pm), ast::pick(res, rt, t), decl, out) || self.ctype(pm, t, decl, out);
    }

    // C's `__int128` around `decl` for a 128-bit integer `t` of module `m` (`c128_kind`); whether it is one.
    fn c128_decl(self: &Self, m: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let k = self.c128_kind(m, t);
        if k == 0 {
            return false;
        }
        out.push_str(if_s(k == 1, "SC_C128_S", "SC_C128_U"));
        if decl.len() != 0 {
            out.push_str(" ");
            out.push_str(decl);
        }
        return true;
    }

    fn ctype_i(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let a = self.p().module_ast_const(pm);
        let y = *unsafe (*a).type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            self.join_decl(bt_c_decl(unsafe y.as_data.builtin), decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            // Base spellings go straight into `out`, then the declarator follows (join_decl with an
            // empty base): no temporary per spelling on this path.
            if unsafe (*self.p().module_ast_const(y.module)).ext(y.as_data.decl).aggregate.is_extern {
                // A header struct, union or enum is its C tag (`struct stat`, `enum color`);
                // `@import("pthread_attr_t")` pins a typedef name.
                let st = out.len();
                if !self.sym_override(y.module, y.as_data.decl, out) {
                    if y.kind == TypeKind::TYPE_ENUM {
                        out.push_str("enum ");
                    } else {
                        out.push_str(
                            if_s(
                                unsafe (*self.p().module_ast_const(y.module)).ext(y.as_data.decl).aggregate.is_union,
                                "union ",
                                "struct ",
                            ),
                        );
                    }
                    self.c_ident(
                        y.module,
                        unsafe (*self.p().module_ast_const(y.module)).at_const(
                            unsafe (*self.p().module_ast_const(y.module)).ext_name(y.as_data.decl),
                        ).as_data.name.text,
                        out,
                    );
                }
                x_alias(self.p(), DefId { module: y.module, node: y.as_data.decl }, out, st);
            } else {
                let st = out.len();
                self.qualified(y.module, unsafe (*self.p().module_ast_const(y.module)).ext_name(y.as_data.decl), out);
                if self.tn_on && !self.no_edges && !self.tn_recent(pm, t, self.ptr_depth == 0, 0) {
                    self.need_name(fnv(out.as_str().slice(st, out.len())), self.ptr_depth == 0);
                }
            }
            self.join_decl("", decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
            self.ptr_depth += 1;
            let ok = self.ctype_ptr(pm, &y, decl, out);
            self.ptr_depth -= 1;
            return ok;
        }
        if y.kind == TypeKind::TYPE_SLICE {
            self.join_decl("SCslice", decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            let qual = replace(&mut self.arr_const, false);
            let n = self.arr_len(pm, &y);
            if n < 0 {
                return false;
            }
            let mut inner = String::new();
            if n != 0 {
                // In the declarator, `const` reaches the innermost element, also a pointer or a
                // function pointer (`T *const p[4]`); an unnamed declarator spells `T const [4]`.
                if qual {
                    inner.push_str("const ");
                }
                inner.push_str(decl);
                inner.push_str("[");
                inner.push_u64(n as u64);
                inner.push_str("]");
                return self.arr_elem_ctype(pm, y.as_data.elem, &inner, out);
            }
            // A zero-length array is zero-sized: no value, member or parameter of it is declared.
            // A macro template, which has no layout to elide by, spells it as a pointer.
            inner.push_str("*");
            inner.push_str(decl);
            self.ptr_depth += 1;
            let ok = self.ctype(pm, y.as_data.elem, &inner, out);
            self.ptr_depth -= 1;
            return ok;
        }
        if y.kind == TypeKind::TYPE_MASK {
            // Lane `i` is bit `i` of the smallest unsigned integer that holds the lanes.
            let n = self.arr_len(pm, &y);
            if n < 0 {
                return false;
            }
            self.join_decl(
                if n <= 8 {
                    "uint8_t"
                } else if n <= 16 {
                    "uint16_t"
                } else if n <= 32 {
                    "uint32_t"
                } else {
                    "uint64_t"
                },
                decl,
                out,
            );
            return true;
        }
        if y.kind == TypeKind::TYPE_SIMD {
            let st = out.len();
            if !self.vec_pack(pm, t, &y, out) {
                out.truncate(st);
                return false;
            }
            self.join_decl("", decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *unsafe (*a).instance(y.as_data.inst);
            let st = out.len();
            if !self.inst_name(pm, &it, out) {
                out.truncate(st);
                return false;
            }
            if self.tn_on && !self.no_edges && !self.tn_recent(
                pm,
                t,
                self.ptr_depth == 0,
                pick(y.concrete, 0, self.subs_gen),
            ) {
                self.need_name(fnv(out.as_str().slice(st, out.len())), self.ptr_depth == 0);
            }
            self.join_decl("", decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_OPAQUE {
            // An opaque handle is spelled as C spells it: the `@import` pin when present (headers
            // that only declare the TAG need `struct x` written out), else the source name.
            let st = out.len();
            if !self.sym_override(y.module, y.as_data.decl, out) {
                let dn = unsafe (*self.p().module_ast_const(y.module)).at_const(y.as_data.decl);
                self.c_ident(
                    y.module,
                    unsafe (*self.p().module_ast_const(y.module)).at_const(dn.as_data.type_alias.name).as_data.name.text,
                    out,
                );
            }
            x_alias(self.p(), DefId { module: y.module, node: y.as_data.decl }, out, st);
            self.join_decl("", decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let cf = unsafe (*self.p().module_ast_const(y.module)).closure_fact(y.as_data.decl);
            if cf != null && unsafe (&*cf).ncaps != 0 {
                let st = out.len();
                if !self.closure_sym_ty(pm, &y, out) {
                    out.truncate(st);
                    return false;
                }
                if self.tn_on {
                    self.need_name(fnv_more(fnv(out.as_str().slice(st, out.len())), "_env"), self.ptr_depth == 0);
                }
                self.join_decl("_env", decl, out);
                return true;
            }
            // A function pointer's result and parameters need no definition to declare it.
            self.ptr_depth += 1;
            let ok = self.fn_ptr_ctype(pm, &y, decl, out);
            self.ptr_depth -= 1;
            return ok;
        }
        return self.ctype_rest(pm, t, &y, decl, out);
    }

    // The element `(pm, t)` of an array declarator `decl`: C needs it complete even below a pointer.
    fn arr_elem_ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let pd = replace(&mut self.ptr_depth, 0);
        let ok = self.ctype(pm, t, decl, out);
        self.ptr_depth = pd;
        return ok;
    }

    // The pointer or reference `y` (of pool `pm`) around `decl`: the pointee spelling, east-const
    // placement, pointer-to-array spirals.
    fn ctype_ptr(self: &mut Self, pm: ModuleId, y: &Ty, decl: str, out: &mut String) bool {
        let mut elm = pm;
        let mut elt = y.as_data.elem;
        if !self.resolve(pm, y.as_data.elem, &mut elm, &mut elt) {
            elm = pm;
            // Unbound param: fall through to the void spelling.
            elt = y.as_data.elem;
        }
        let el = *unsafe (*self.p().module_ast_const(elm)).type_at(elt);
        let mut cp = y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8;
        if y.kind == TypeKind::TYPE_REFERENCE {
            cp = y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
        }
        if el.kind == TypeKind::TYPE_ARRAY && self.is_zst(elm, elt) {
            // A zero-sized array (zero length, or zero-sized elements) has no C type: a pointer to
            // one spells as a bare data pointer (never dereferenced; arithmetic on it is folded).
            if cp {
                out.push_str("const ");
            }
            out.push_str("void *");
            out.push_str(decl);
            return true;
        }
        if el.kind == TypeKind::TYPE_ARRAY && self.ptr_wraps(elm, elt) {
            if cp {
                out.push_str("const ");
            }
            if !self.wrap_name(elm, elt, out) {
                return false;
            }
            out.push_str(" *");
            out.push_str(decl);
            return true;
        }
        if el.kind == TypeKind::TYPE_ARRAY && self.arr_len(elm, &el) > 0 {
            // Pointer-to-fixed-array spirals: `(*decl)[N]`. The element takes no qualifier: C11
            // converts no pointer to an array into one to an array of differently qualified
            // elements, so `&a` could not initialize a `*const [T; N]`.
            let mut inner = String::new();
            inner.push_str("(*");
            inner.push_str(decl);
            inner.push_str(")[");
            inner.push_u64(self.arr_len(elm, &el) as u64);
            inner.push_str("]");
            return self.arr_elem_ctype(elm, el.as_data.arr.elem, &inner, out);
        }
        let mut inner = String::new();
        let mut el_ptr = el.kind == TypeKind::TYPE_POINTER || el.kind == TypeKind::TYPE_REFERENCE;
        if el.kind == TypeKind::TYPE_FUNCTION {
            // A function value spells as a function pointer unless it is a closure environment.
            let cf = unsafe (*self.p().module_ast_const(el.module)).closure_fact(el.as_data.decl);
            el_ptr = cf == null || unsafe (&*cf).ncaps == 0;
        }
        if cp && el_ptr {
            // The element is itself a pointer: `const` must qualify the POINTER (east:
            // `char *const *`), not its pointee (an illegal second-level qualifier).
            inner.push_str("const *");
        } else {
            inner.push_str("*");
        }
        inner.push_str(decl);
        if cp && !el_ptr {
            let st = out.len();
            let ok = self.ctype(elm, elt, &inner, out);
            if !out.as_str().slice(st, out.len()).starts_with("const ") {
                out.insert_str(st, "const ");
            }
            return ok;
        }
        let ok = self.ctype(elm, elt, &inner, out);
        return ok;
    }

    /// Whether a pointer to array `(pm, t)` spells as a pointer to its wrapper struct
    /// (`wrap_name`): the array has a positive length at every level and its innermost element is
    /// a struct, union, enum with payloads or generic instance the emitter defines. C needs the
    /// element complete to declare an array of it, even below a pointer, and inside the definition
    /// of a self or mutually recursive aggregate it is not; a pointer to an incomplete struct is
    /// legal C. The wrapper has the array's size, alignment and layout, so pointer arithmetic
    /// and the ABI are the array pointer's, and every access reads the array member `e`.
    pub(package) fn ptr_wraps(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        if y.kind != TypeKind::TYPE_ARRAY || self.arr_len(rm, &y) <= 0 {
            return false;
        }
        let h0 = self.hide_from(env, rm, rt);
        let r = !self.is_zst(rm, y.as_data.arr.elem) && self.agg_elem(rm, y.as_data.arr.elem);
        self.unhide(h0);
        return r;
    }

    // Spell the wrapper struct name of pointee array `(pm, t)` (`ptr_wraps`) into `out`:
    // `<element>__a<N>` with one `_<M>` per inner dimension, and record the use (the typedef
    // only) and, once per mangler, the definition request.
    fn wrap_name(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        // The array spelled around a marker declarator gives the element name and the dimensions:
        // `Node @[3][2]`. Neither spelling is text the output uses: no edge, no type need.
        let ne = replace(&mut self.no_edges, true);
        let mut arr = String::new();
        let ok = self.ctype(pm, t, "@", &mut arr);
        let mut body = String::new();
        let mut ok2 = ok;
        let mut at: usize = 0;
        if ok {
            let a = arr.as_str();
            while a.byte_at(at) != b'@' {
                at += 1;
            }
        }
        let st = out.len();
        if ok {
            let a = arr.as_str();
            let mut e = at;
            while e > 0 && a.byte_at(e - 1) == b' ' {
                e -= 1;
            }
            out.push_str(a.slice(0, e));
            out.push_str("__a");
            for k in at + 2..a.len() {
                let c = a.byte_at(k);
                if c == b']' {
                    continue;
                }
                out.push_byte(
                    if c == b'[' {
                        b'_'
                    } else {
                        c
                    },
                );
            }
        }
        let h = fnv(out.as_str().slice(st, out.len()));
        if ok && !self.wrap_seen.contains(&h) {
            self.wrap_seen.insert(h);
            let nm = out.as_str().slice(st, out.len());
            body.push_str("struct ");
            body.push_str(nm);
            body.push_str(" {\n  ");
            ok2 = self.ctype(pm, t, "e", &mut body);
            body.push_str(";\n};\n");
            let lo = self.layout_sub(pm, t);
            if lo.ok {
                body.push_str("_Static_assert(sizeof(");
                body.push_str(nm);
                body.push_str(") == ");
                body.push_u64(lo.size);
                body.push_str(" && _Alignof(");
                body.push_str(nm);
                body.push_str(") == ");
                body.push_u64(lo.align);
                body.push_str(", \"super-c layout model mismatch: ");
                body.push_str(nm);
                body.push_str("\");\n");
            }
            let el = arr.as_str().slice(0, at);
            self.wrap_reqs.push(WrapReq { h: h, elem: String::from_str(el.trim()), body: body });
        }
        // Journaled once per module, gate hit or not: the first claimant may vanish.
        if ok2 && self.rec_on && self.rec_dup_once(h ^ 21) {
            for k in 0..self.wrap_reqs.len() {
                if self.wrap_reqs[k].h == h {
                    let mut ev = RecEv::blank(RK_WRAP);
                    ev.h = h;
                    ev.s1 = self.wrap_reqs[k].elem.clone();
                    ev.s2 = self.wrap_reqs[k].body.clone();
                    self.rec.push(ev);
                    break;
                }
            }
        }
        self.no_edges = ne;
        if ok2 && self.tn_on && !self.no_edges {
            self.need_name(h, false);
        }
        return ok2;
    }

    /// The C type results `tys` (pool `pm`) return in when C cannot return them as they are: the
    /// result pack `__sc_ret<n>` with `__<type>` per result for several results, `__sc_reta__<type>`
    /// for one fixed array (C returns no array). One C struct per result list, so a function and
    /// every function pointer with those results share it. Members `_<i>` hold the stored results (a
    /// zero-sized one has none), `_a` the array; with none stored the spelling is `void`. The
    /// definition is requested once per mangler (`pack_reqs`) and the spelling records the need of
    /// the current context (by value at pointer depth 0). False when a result has no spelling.
    pub(package) fn ret_pack(self: &mut Self, pm: ModuleId, tys: &Vector<TypeId>, out: &mut String) bool {
        let arr = tys.len() == 1;
        let mut stored: u32 = 0;
        for i in 0..tys.len() {
            if !self.is_zst(pm, tys[i]) {
                stored += 1;
            }
        }
        if stored == 0 {
            out.push_str("void");
            return true;
        }
        let st = out.len();
        let ne = replace(&mut self.no_edges, true);
        if arr {
            out.push_str("__sc_reta");
        } else {
            out.push_str("__sc_ret");
            out.push_u64(tys.len() as u64);
        }
        let mut ok = true;
        for i in 0..tys.len() {
            out.push_str("__");
            if !self.type_m(pm, tys[i], out) {
                ok = false;
                break;
            }
        }
        let h = fnv(out.as_str().slice(st, out.len()));
        if ok && !self.pack_seen.contains(&h) {
            let nm = String::from_str(out.as_str().slice(st, out.len()));
            let mut body = String::from_str("typedef struct ");
            body.push_string(&nm);
            body.push_str(" ");
            body.push_string(&nm);
            body.push_str(";\nstruct ");
            body.push_string(&nm);
            body.push_str(" {\n");
            let pd = replace(&mut self.ptr_depth, 0);
            for i in 0..tys.len() {
                if !ok {
                    break;
                }
                if self.is_zst(pm, tys[i]) {
                    continue;
                }
                let mut mn = String::from_str("_");
                if arr {
                    mn.push_str("a");
                } else {
                    mn.push_u64(i as u64);
                }
                body.push_str("  ");
                ok = self.ctype(pm, tys[i], &mn, &mut body);
                body.push_str(";\n");
            }
            self.ptr_depth = pd;
            body.push_str("};\n");
            if ok {
                self.pack_seen.insert(h);
                self.pack_reqs.push(WrapReq { h: h, elem: nm, body: body });
            }
        }
        self.no_edges = ne;
        if !ok {
            out.truncate(st);
            return false;
        }
        self.pack_use(h);
        return true;
    }

    /// The C struct of vector `t` (`y`, pool `pm`): `__sc_v<N>_<lane>`, defined once per mangler as a
    /// pack (`pack_reqs`, `vec_def`).
    fn vec_pack(self: &mut Self, pm: ModuleId, t: TypeId, y: &Ty, out: &mut String) bool {
        let n = self.arr_len(pm, y);
        let st = out.len();
        let ne = replace(&mut self.no_edges, true);
        let ok = n > 0 && self.type_m(pm, t, out);
        self.no_edges = ne;
        if !ok {
            return false;
        }
        let nm = String::from_str(out.as_str().slice(st, out.len()));
        let lo = self.layout_sub(pm, t);
        return lo.ok && self.vec_def(pm, y.as_data.arr.elem, &nm, n as u64, lo.size, lo.align);
    }

    /// The pack of vector struct `nm`, `n` lanes of `elem` (pool `pm`) in `size` bytes aligned to
    /// `align`: `_Alignas(A) <lane> l[N]`. Under `vec_regs`, a vector of 2 to 16 bytes whose alignment
    /// is its size holds `<lane> l __attribute__((vector_size(S)))` instead, so the C ABI passes it in
    /// one vector register, not lane by lane (an aggregate of floats is a homogeneous aggregate, of
    /// integers two words); its lanes have no address: code that takes one spells `((T *)&v)[i]`. A
    /// wider one up to `vec_reg_bytes` holds a C vector too, of the type `__sc_g<N>_<lane>` that keeps
    /// the alignment of 16 (a member cannot lower it), and the x86-64 C ABI passes it in one register;
    /// another wider one of 16-byte chunks also names them, `c[k]` in a union with `l`: a split
    /// operation reads and writes its chunks in place (`vec_chunked`).
    fn vec_def(self: &mut Self, pm: ModuleId, elem: TypeId, nm: str, n: u64, size: u64, align: u64) bool {
        let h = fnv(nm);
        if !self.pack_seen.contains(&h) {
            let reg = self.vec_regs && n >= 2 && (size <= 16 && align == size || size <= self.vec_reg_bytes && align == 16);
            let k = size / 16;
            let wide = !reg && self.vec_chunked(size, align) && n % k == 0 && n / k >= 2;
            let mut el = String::new();
            let mut lane = String::from_str("l");
            let mut gv = String::new();
            if size > 16 && reg {
                // `__sc_v<N>_<lane>` -> `__sc_g<N>_<lane>`.
                gv.format_into("__sc_g{}", nm.slice(6, nm.len()));
                if !self.ctype(pm, elem, &gv, &mut el) {
                    return false;
                }
                gv = format("typedef {} __attribute__((vector_size({}), aligned({})));\n", el.as_str(), size, align);
                el = format("__sc_g{} l", nm.slice(6, nm.len()));
            } else {
                if !reg {
                    lane.format_into("[{}]", n);
                }
                if !self.ctype(pm, elem, &lane, &mut el) {
                    return false;
                }
                if reg {
                    el.format_into(" __attribute__((vector_size({})))", size);
                } else {
                    el.insert_str(0, format("_Alignas({}) ", align).as_str());
                }
            }
            if wide {
                // `__sc_v<N>_<lane>` -> `__sc_v<N/k>_<lane>`, its 16-byte chunk.
                let mut cn = format("__sc_v{}", n / k);
                cn.push_str(nm.slice(6 + nm.slice(6, nm.len()).find("_") as usize, nm.len()));
                if !self.vec_def(pm, elem, &cn, n / k, 16, 16) {
                    return false;
                }
                el = format("union {{\n    {};\n    {} c[{}];\n  }}", el.as_str(), cn.as_str(), k);
            }
            // The lane check (`ir::CHECK_LANES`) names its index and lane count; every TU that
            // indexes a vector needs the vector complete, so its definition carries the helper.
            let body = format(
                "{}typedef struct {} {};\nstruct {} {{\n  {};\n}};\n_Static_assert(sizeof({}) == {} && _Alignof({}) == {}, \"super-c layout model mismatch: {}\");\n{}",
                gv.as_str(),
                nm,
                nm,
                nm,
                el.as_str(),
                nm,
                size,
                nm,
                align,
                nm,
                LANE_CHECK_C,
            );
            self.pack_seen.insert(h);
            self.pack_reqs.push(WrapReq { h: h, elem: String::from_str(nm), body: body });
        }
        self.pack_use(h);
        return true;
    }

    /// The lane-check helpers (`LANE_CHECK_C`) as a definition of their own: a check emitted where no
    /// vector type is spelled needs them too (a vector load or store whose lanes a target without vector
    /// registers copies one by one, `__sc_bounds_vec`).
    pub(package) fn lane_check_use(self: &mut Self) {
        let nm = "__sc_lane_check";
        let h = fnv(nm);
        if !self.pack_seen.contains(&h) {
            self.pack_seen.insert(h);
            self.pack_reqs.push(WrapReq { h: h, elem: String::from_str(nm), body: String::from_str(LANE_CHECK_C) });
        }
        self.pack_use(h);
    }

    /// Whether a vector of `size` bytes aligned to `align` names its 16-byte chunks (`c[k]`, `vec_def`).
    pub(package) const fn vec_chunked(self: &Self, size: u64, align: u64) bool {
        return self.vec_regs && size > self.vec_reg_bytes && size % 16 == 0 && align == 16;
    }

    // Journal pack `h` (`pack_reqs`) and record the current context's need of its definition.
    fn pack_use(self: &mut Self, h: u64) {
        // Journaled once per module, gate hit or not: the first claimant may vanish.
        if self.rec_on && self.rec_dup_once(h ^ 22) {
            for k in 0..self.pack_reqs.len() {
                if self.pack_reqs[k].h == h {
                    let mut ev = RecEv::blank(RK_PACK);
                    ev.h = h;
                    ev.s1 = self.pack_reqs[k].elem.clone();
                    ev.s2 = self.pack_reqs[k].body.clone();
                    self.rec.push(ev);
                    break;
                }
            }
        }
        if self.tn_on && !self.no_edges {
            self.need_name(h, self.ptr_depth == 0);
        }
    }

    /// Whether result `(pm, t)` is a fixed array of positive length: C returns it in its carrier
    /// (`ret_pack`).
    pub(package) fn arr_result(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        if t == TYPE_NONE || !self.resolve(pm, t, &mut rm, &mut rt) {
            return false;
        }
        let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
        return y.kind == TypeKind::TYPE_ARRAY && self.arr_len(rm, &y) > 0;
    }

    /// `ret_pack` of the results of function value type `(pm, t)` (a function pointer, function
    /// item or closure type, or a `dyn fn`, behind references), spelled by value. False when the
    /// type is none of those or C returns its results as they are.
    pub(package) fn fn_ret_pack(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        let mut rm = pm;
        let mut rt = t;
        for _ in 0..8 {
            if !self.resolve(rm, rt, &mut rm, &mut rt) {
                return false;
            }
            let y = *unsafe (*self.p().module_ast_const(rm)).type_at(rt);
            if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
                rt = y.as_data.elem;
                continue;
            }
            if y.kind == TypeKind::TYPE_DYN {
                let it = *unsafe (*self.p().module_ast_const(rm)).instance(y.as_data.inst);
                if it.decl != NODE_NONE {
                    return false;
                }
                rt = it.args[0];
                continue;
            }
            if y.kind != TypeKind::TYPE_FUNCTION {
                return false;
            }
            let sm = pick(y.fn_sig(), rm, y.module);
            let fa = self.p().module_ast_const(sm);
            let cf = unsafe (*fa).closure_fact(y.as_data.decl);
            let cn = self.push_closure_subs(rm, &y);
            let nr = sig_len(fa, &y, cf, true);
            if nr == 0 || nr == 1 && !self.arr_result(sm, sig_ty(fa, &y, cf, true, 0)) {
                if cn != 0 {
                    self.pop_subs(cn);
                }
                return false;
            }
            let mut tys = Vector::<TypeId>::new();
            for i in 0..nr {
                tys.push(sig_ty(fa, &y, cf, true, i));
            }
            let pd = replace(&mut self.ptr_depth, 0);
            let ok = self.ret_pack(sm, &tys, out);
            self.ptr_depth = pd;
            if cn != 0 {
                self.pop_subs(cn);
            }
            return ok;
        }
        return false;
    }

    /// Record result pack request `rq` unless one of its name is recorded (a shard merge, a
    /// journal replay).
    pub(package) fn pack_take(self: &mut Self, rq: WrapReq) {
        if !self.pack_seen.contains(&rq.h) {
            self.pack_seen.insert(rq.h);
            self.pack_reqs.push(rq);
        }
    }

    /// Record wrapper request `rq` unless one of its name is recorded (a shard merge, a journal
    /// replay).
    pub(package) fn wrap_take(self: &mut Self, rq: WrapReq) {
        if !self.wrap_seen.contains(&rq.h) {
            self.wrap_seen.insert(rq.h);
            self.wrap_reqs.push(rq);
        }
    }

    // Whether array element `(pm, t)`, through nested arrays of positive length, is a struct,
    // union, enum with payloads or generic instance the emitter defines.
    fn agg_elem(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let a = self.p().module_ast_const(rm);
        let y = *unsafe (*a).type_at(rt);
        if y.kind == TypeKind::TYPE_INSTANCE {
            return true;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            if self.arr_len(rm, &y) <= 0 {
                return false;
            }
            let h0 = self.hide_from(env, rm, rt);
            let r = self.agg_elem(rm, y.as_data.arr.elem);
            self.unhide(h0);
            return r;
        }
        if y.kind != TypeKind::TYPE_STRUCT && y.kind != TypeKind::TYPE_ENUM {
            return false;
        }
        let da = self.p().module_ast_const(y.module);
        if unsafe (*da).ext(y.as_data.decl).aggregate.is_extern {
            return false;
        }
        return y.kind == TypeKind::TYPE_STRUCT || unsafe (*da).enum_has_payload(y.as_data.decl);
    }

    // The remaining kinds of `(pm, t)` (`y`): dyn fat values, generic parameters, `void`.
    fn ctype_rest(self: &mut Self, pm: ModuleId, t: TypeId, y: &Ty, decl: str, out: &mut String) bool {
        if y.kind == TypeKind::TYPE_DYN {
            let st = out.len();
            let ok = self.dyn_stem(pm, y, out);
            if !ok {
                out.truncate(st);
            } else {
                self.join_decl("__dyn", decl, out);
                self.dyn_reqs.push(DynReq { pm: pm, t: t });
                if self.rec_on {
                    let mut ev = RecEv::blank(RK_MDYN);
                    ev.a = pm;
                    ev.b = t;
                    self.rec.push(ev);
                }
            }
            return ok;
        }
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_ASSOC {
            let mut rm: ModuleId = 0;
            let mut rt = TYPE_NONE;
            let mut env: usize = 0;
            if self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
                let h0 = self.hide_from(env, rm, rt);
                let ok = self.ctype(rm, rt, decl, out);
                self.unhide(h0);
                return ok;
            }
            if self.macro_on && y.kind == TypeKind::TYPE_GENERIC {
                self.generic_param_name(y, out);
                self.join_decl("", decl, out);
                return true;
            }
        }
        // TYPE_NEVER, TYPE_ERROR, unbound TYPE_GENERIC and every remaining kind spell as `void`.
        self.join_decl("void", decl, out);
        return true;
    }

    /// `<Qualified>[__<arg>...]` with trailing arguments equal to their parameter's default elided
    /// (`is_default_arg`): `String<Global>` -> `String`, `Map<K, V, Global, DefaultHash>` -> `Map__K__V`. A symbol segment unless
    /// inside a C type spelling (`inst_type_name`).
    pub(package) fn inst_name(self: &mut Self, pm: ModuleId, it: &TyInstance, out: &mut String) bool {
        self.seg_depth += 1;
        let r = self.inst_name_i(pm, it, out);
        self.seg_depth -= 1;
        return r;
    }

    /// `inst_name` for a C type name the output spells: records type edges.
    pub(package) fn inst_type_name(self: &mut Self, pm: ModuleId, it: &TyInstance, out: &mut String) bool {
        self.type_depth += 1;
        let r = self.inst_name(pm, it, out);
        self.type_depth -= 1;
        return r;
    }

    fn inst_name_i(self: &mut Self, pm: ModuleId, it: &TyInstance, out: &mut String) bool {
        if self.p().has_gen_syntax {
            let da = self.p().module_ast_const(it.module);
            if unsafe (*da).at_const(it.decl).kind == NodeKind::NODE_STRUCT && unsafe (*da).ext(it.decl).aggregate.is_generative {
                let mut ga: [TypeId; 8] = [TYPE_NONE; 8];
                let mut all_ok = true;
                for k in 0..it.n {
                    let mut g = TYPE_NONE;
                    if !self.ground_l(pm, unsafe it.args[k as usize], pm, self.subs.len(), &mut g, 0) {
                        all_ok = false;
                        break;
                    }
                    ga[k as usize] = g;
                }
                if all_ok {
                    let pa = self.p().module_ast_ptr(pm);
                    let raw = unsafe (*pa).intern_instance(it.module, it.decl, &ga[0], it.n);
                    let gm = self.p().gen_ty_of(raw);
                    if gm != TYPE_NONE {
                        let gy = *unsafe (*pa).type_at(gm);
                        let gnm = unsafe (*self.p().module_ast_const(gy.module)).ext_name(gy.as_data.decl);
                        self.qualified(gy.module, gnm, out);
                        return true;
                    }
                }
            }
        }
        let base9 = out.len();
        let nm = unsafe (*self.p().module_ast_const(it.module)).ext_name(it.decl);
        self.qualified(it.module, nm, out);
        let mut ne = it.n;
        while ne > 0 {
            let mut gm = pm;
            let mut gt = unsafe it.args[(ne - 1) as usize];
            if !self.resolve(pm, gt, &mut gm, &mut gt) {
                break;
            }
            if self.is_default_arg(it.module, it.decl, ne - 1, gm, gt) {
                ne -= 1;
            } else {
                break;
            }
        }
        if !self.args_m(pm, it, ne, out) {
            return false;
        }
        // A vector's or mask's anchor names its methods only: its storage is not the struct.
        if self.agg_on && self.p().tt.deref().get_ref().vec_of(it.module, it.decl, &it.args[0]).kind == TypeKind::TYPE_ERROR {
            let h9 = fnv(out.as_str().slice(base9, out.len()));
            let new9 = switch self.agg_seen.get(&h9) {
                Some(_v) => false,
                None => true,
            };
            if new9 {
                self.agg_seen.insert(h9, 1);
                let sn9 = subs_copy(&self.subs);
                self.agg_reqs.push(AggReq { pm: pm, it: *it, subs: sn9 });
                if self.sh_on {
                    self.sh_agg_k.push(h9);
                }
            }
            if self.rec_on && self.rec_dup_once(h9 ^ 14) {
                let mut ev = RecEv::blank(RK_AGG);
                ev.h = h9;
                ev.a = pm;
                ev.b = it.module;
                ev.c = it.decl;
                ev.d = it.n;
                for k9 in 0..it.n {
                    ev.xs.push(unsafe it.args[k9 as usize]);
                }
                ev.subs = subs_copy(&self.subs);
                self.rec.push(ev);
            }
        }
        return true;
    }

    /// One journaled dup attempt per (gate key, current module): true the first time only.
    pub(package) fn rec_dup_once(self: &mut Self, k: u64) bool {
        let mixed = k.wrapping_mul(1099511628211u64) ^ self.mark_ctx as u64;
        if self.rec_dups.contains(&mixed) {
            return false;
        }
        self.rec_dups.insert(mixed);
        return true;
    }

    /// Journal replay of one recorded instance-spelling attempt: the same agg_seen gate the live
    /// spelling ran, so first-claimant order across cached and re-emitted modules stays exact.
    pub(package) fn tuc_replay_agg(self: &mut Self, ev: &RecEv) {
        let hit = switch self.agg_seen.get(&ev.h) {
            Some(_v) => true,
            None => false,
        };
        if hit {
            return;
        }
        self.agg_seen.insert(ev.h, 1);
        let mut it = TyInstance { module: ev.b as ModuleId, decl: ev.c, n: ev.d as u8 };
        for k in 0..it.n {
            unsafe it.args[k as usize] = ev.xs[k as usize];
        }
        let sn = subs_copy(&ev.subs);
        self.agg_reqs.push(AggReq { pm: ev.a as ModuleId, it: it, subs: sn });
    }
}

// The parameter (`ret` false) or return (`ret` true) list length of function value type `y`: a closure's
// from its recorded facts `cf` (its syntax may be released), anything else's from its declaration.
const fn sig_len(fa: *const Ast, y: &Ty, cf: *const ClosureFact, ret: bool) u32 {
    if y.fn_sig() {
        return unsafe (*fa).sig_len(y, ret);
    }
    if cf != null {
        let c = unsafe &*cf;
        return pick(ret, c.nrets, c.nparams);
    }
    return sig_list(fa, y, ret).len;
}

// The declared parameter or return list of function or function type `y`.
const fn sig_list(fa: *const Ast, y: &Ty, ret: bool) NodeList {
    let mut ps = NodeList { start: 0, len: 0 };
    let mut rs = NodeList { start: 0, len: 0 };
    let _ = unsafe (*fa).sig_lists(y.as_data.decl, &mut ps, &mut rs);
    return pick(ret, rs, ps);
}

// Type `i` of that list. An unannotated parameter takes the type recorded on the parameter itself.
fn sig_ty(fa: *const Ast, y: &Ty, cf: *const ClosureFact, ret: bool, i: u32) TypeId {
    if y.fn_sig() {
        return unsafe (*fa).sig_at(y, ret, i);
    }
    if cf != null {
        let c = unsafe &*cf;
        let k = if ret {
            c.ncaps + c.nparams + i
        } else {
            c.ncaps + i
        };
        return unsafe (*fa).caps_of(cf)[k as usize].ty;
    }
    let id = unsafe (*fa).list(sig_list(fa, y, ret))[i as usize];
    let n = unsafe (*fa).at_const(id);
    if n.kind == NodeKind::NODE_PARAMETER && (ret || n.as_data.parameter.ty != NODE_NONE) {
        return unsafe (*fa).type_of(n.as_data.parameter.ty);
    }
    return unsafe (*fa).type_of(id);
}

/// `a` when `c` holds, else `b`.
/// The C value of niche `k`'s word that is `none` (`lay::Niche.none`): a view's length `(size_t)-1`.
pub(package) fn niche_none(k: lay::Niche, out: &mut String) {
    if k.kind == lay::NK_VIEW {
        out.push_str("(size_t)-1");
    } else if k.kind == lay::NK_RANGE {
        out.format_into("{}u", k.none);
    } else if k.kind == lay::NK_IRANGE && k.none == 0x8000000000000000u64 {
        out.push_str("(-9223372036854775807 - 1)");
    } else if k.kind == lay::NK_IRANGE || k.kind == lay::NK_TAG || k.kind == lay::NK_DISC {
        out.format_into("{}", k.none as i64);
    } else {
        out.format_into("{}", k.none);
    }
}

/// The key of interface `iface`'s conformances in a section's method log (`Mangler.mlog`), by the
/// interface's name: `driver::tuc::method_surface` gives each the conformances to every interface of
/// that name.
pub(package) fn conf_key(p: &loader::Package, iface: DefId) u64 {
    let a = p.module_ast_const(iface.module);
    let n = unsafe (*a).at_const(unsafe (*a).ext_name(iface.node)).as_data.name.text;
    return fnv(p.modules.at(iface.module as usize).source.as_str().slice(n.start as usize, n.end as usize)) ^ CONF_SALT;
}

// Tells the conformance keys (`conf_key`) apart from the method names' hashes.
const CONF_SALT: u64 = 0x636F6E666F726D73;

pub(package) const fn if_s(c: bool, a: str<'static>, b: str<'static>) str<'static> {
    if c {
        return a;
    }
    return b;
}

// Range pattern bounds `lo..=hi` as a symbol segment after its base: `_r`, then each bound as
// `push_cval` spells it or `x` when open (`u32_r1_x` is `u32 is 1..`).
fn range_segment(lo: i128, hi: i128, has_lo: bool, has_hi: bool, out: &mut String) {
    out.push_str("_r");
    for k in 0..2 {
        let (has, v) = if k == 0 {
            (has_lo, lo)
        } else {
            (has_hi, hi)
        };
        if k == 1 {
            out.push_str("_");
        }
        if !has {
            out.push_str("x");
        } else if v.is_negative() {
            out.push_str("n");
            out.push_u64((i128::zero() - v).limb(0));
        } else {
            out.push_u64(v.limb(0));
        }
    }
}

// A const-generic argument as a symbol segment: its decimal digits, with `n` for a minus sign (a C
// identifier has no `-`; a position is const for every instance of its generic, so no type segment
// shares it).
fn push_cval(out: &mut String, v: i64, bt: BuiltinType) {
    if v < 0 && !bt_is_unsigned(bt) {
        out.push_str("n");
        out.push_u64((v as u64).wrapping_neg());
    } else {
        out.push_u64(v as u64);
    }
}

// The vector lane check (`ir::CHECK_LANES`): the index and the lane count in the trap; the range check
// of a vector load or store (`ir::CHECK_VEC`): the lane count, the start and the length; and a lane
// operation's trap. Every vector type's definition carries it, so a program without vectors has none.
const LANE_CHECK_C: str<'static> = M"(#ifndef SC_LANE_CHECK
#define SC_LANE_CHECK
static _Noreturn __attribute__((unused, cold, noinline)) void __sc_lane_oob(size_t __i, size_t __n) {
  char __m[96];
  snprintf(__m, sizeof __m, "index out of bounds: the index is %llu but the length is %llu", (unsigned long long)__i,
           (unsigned long long)__n);
  __sc_panic(__m);
}
static __attribute__((unused)) inline size_t __sc_lane(size_t __i, size_t __n) {
  if (__i >= __n) __sc_lane_oob(__i, __n);
  return __i;
}
static _Noreturn __attribute__((unused, cold, noinline)) void __sc_vec_oob(size_t __i, size_t __n, size_t __w) {
  char __m[128];
  snprintf(__m, sizeof __m, "index out of bounds: %llu lanes from %llu but the length is %llu", (unsigned long long)__w,
           (unsigned long long)__i, (unsigned long long)__n);
  __sc_panic(__m);
}
static __attribute__((unused)) inline size_t __sc_bounds_vec(size_t __i, size_t __n, size_t __w) {
  if (__i > __n || __w > __n - __i) __sc_vec_oob(__i, __n, __w);
  return __i;
}
/* A masked or gather access's trap: bit `i` of `__f` is set when active lane `i` is out of bounds; the
   lowest names itself and its element, `__x + i` from start `__x` (`__start`), or index `__x`. */
static _Noreturn __attribute__((unused, cold, noinline)) void __sc_mem_oob(uint64_t __f, uint64_t __x, size_t __n, int __start) {
  unsigned __l = (unsigned)__builtin_ctzll(__f);
  char __m[160];
  if (__start)
    snprintf(__m, sizeof __m, "lane %u: index out of bounds: the index is %llu + %u but the length is %llu", __l,
             (unsigned long long)__x, __l, (unsigned long long)__n);
  else
    snprintf(__m, sizeof __m, "lane %u: index out of bounds: the index is %llu but the length is %llu", __l,
             (unsigned long long)__x, (unsigned long long)__n);
  __sc_panic(__m);
}
/* A vector operation's lane trap: bit `i` of `__f0` (failure `__m0`) or of `__f1` (failure `__m1`) is
   set when lane `i` fails; the lowest failing lane names itself. `__sc_lane_ovf` keeps an overflow
   failure only in a build that checks overflow (the scalar `+ - *` rule). */
static _Noreturn __attribute__((unused, cold, noinline)) void __sc_panic_lane(uint64_t __f0, uint64_t __f1, const char *__m0, const char *__m1) {
  unsigned __l = (unsigned)__builtin_ctzll(__f0 | __f1);
  char __m[128];
  snprintf(__m, sizeof __m, "lane %u: %s", __l, (__f0 >> __l & 1) ? __m0 : __m1);
  __sc_panic(__m);
}
#ifdef SC_ARITH_WRAP
#define __sc_lane_ovf(f) ((void)(f), 0)
#else
#define __sc_lane_ovf(f) (f)
#endif
/* A NaN with its quiet bit set: `min_num`/`max_num` of two NaNs. */
static __attribute__((unused)) inline float __sc_qnan_float(float __x) {
  union { float f; uint32_t u; } __v = { __x };
  __v.u |= 0x400000u;
  return __v.f;
}
static __attribute__((unused)) inline double __sc_qnan_double(double __x) {
  union { double f; uint64_t u; } __v = { __x };
  __v.u |= 0x8000000000000ull;
  return __v.f;
}
#define __sc_qnan(x) _Generic((x), float: __sc_qnan_float, double: __sc_qnan_double)(x)
/* An accumulator's lane loop unrolls by eight at most: the accumulators stay in memory. */
#if defined(__clang__)
#define __SC_LANES _Pragma("clang loop unroll_count(8)")
#elif defined(__GNUC__)
#define __SC_LANES _Pragma("GCC unroll 8")
#else
#define __SC_LANES
#endif
#endif
)";

/// Whether the planner may call a backend entry: the table has one the build's features hold, and
/// SC_SIMD_SCALAR (a test switch) is not 1.
/// The widest vector in one register under build features `fs` (`Mangler.vec_reg_bytes`).
const fn vec_reg_bytes(fs: cf::CpuFeatureSet) u64 {
    return if cf::has(fs, cf::F_AVX512F) {
        64
    } else if cf::has(fs, cf::F_AVX) {
        32
    } else {
        16
    };
}

pub(package) fn simd_enabled(pk: &loader::Package) bool {
    if stdlib::env_is("SC_SIMD_SCALAR", "1") {
        return false;
    }
    for i in 0..pk.simd_table.len() {
        if cf::contains(cf::join(pk.features, pk.fn_union), pk.simd_table.at(i).fs) {
            return true;
        }
    }
    return false;
}

/// The declaration of `std::crypto::secret::Secret`, NODE_NONE when package `p` does not load its module.
fn secret_decl(p: &loader::Package) loader::LookupHit {
    let m = p.find("std::crypto::secret");
    if m < 0 {
        return loader::LookupHit { node: NODE_NONE, mid: 0 };
    }
    return loader::LookupHit { node: p.lookup(loader::FROM_ANY, m as ModuleId, "Secret", true), mid: m as ModuleId };
}
