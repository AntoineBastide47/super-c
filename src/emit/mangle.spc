// Frozen C symbol-naming and type-spelling authority for the streaming backend: regenerates every
// C identifier, mangled symbol, and C11 declarator from package AST pools and an explicit generic
// substitution stack (`MSub`). Inputs are resolved concrete types; constructs outside the frozen
// subset refuse (`false`) instead of guessing. Shared read-only tables (`prepare_shared`) allow
// parallel shard manglers without synchronization.
import ast::ast as *;
import ir::layout as lay;
import lexer::token as tok;
import module::loader as loader;
import graph::items as gitems;
import ir::interp as iri;
import ir::cpu_features as cf;
import target::table as tgt;
import stdlib;
import std::parallel::arc;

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

fn push_i128_limbs(out: &mut String, v: &i128) {
    out.push_u64(v.limb(0));
    out.push_str("x");
    out.push_u64(v.limb(1));
}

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

const fn upper_at(s: str, k: usize, digit: bool) bool {
    if k >= s.len() {
        return false;
    }
    let c = s.byte_at(k);
    return c >= b'A' && c <= b'Z' || digit && c >= b'0' && c <= b'9';
}

const fn prefix_upper(s: str, prefix: str) bool {
    return s.starts_with(prefix) && upper_at(s, prefix.len(), false);
}

const fn lower_at(s: str, k: usize) bool {
    return k < s.len() && s.byte_at(k) >= b'a' && s.byte_at(k) <= b'z';
}

pub(package) const fn c_std_macro(s: str) bool {
    if s.len() == 0 {
        return false;
    }
    let c0 = s.byte_at(0);
    if c0 >= b'A' && c0 <= b'Z' {
        if c0 == b'E' {
            return upper_at(s, 1, true);
        }
        if s.starts_with("INT") || s.starts_with("UINT") {
            return s.ends_with("_MAX") || s.ends_with("_MIN") || s.ends_with("_C") || s.ends_with("_WIDTH");
        }
        if s.starts_with("PRI") || s.starts_with("SCN") {
            return lower_at(s, 3) || s.len() > 3 && s.byte_at(3) == b'X';
        }
        if s.starts_with("M_") {
            return upper_at(s, 2, true);
        }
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

const C_EXT_NAMES: str<'static> = M"(asprintf vasprintf fgetln funopen setbuffer setlinebuf arc4random arc4random_uniform
arc4random_buf reallocarray qsort_r getprogname setprogname strlcpy strlcat strsep memmem strcasestr strnstr
memset_s explicit_bzero timegm timelocal wcslcpy wcslcat)";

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

// Sorted lookup entry mapping a mangled base identifier `key` to its emitted definition index.
struct BaseIdx<'a> {
    pub(package) key: str<'a>,
    pub(package) idx: u32,
}

const fn base_idx_cmp(a: &BaseIdx, b: &BaseIdx) i32 {
    return a.key.cmp(&b.key);
}

/// Per-emitter symbol mangler, substitution stack, dependency edge recorder, and layout/niche
/// facade. Ownership: `pkg`, `base` (when shared), and `fn_pred` must outlive `Mangler`.
pub(package) struct Mangler {
    pub(package) pkg: *const loader::Package,
    pub(package) mangle: bool,
    ph_global: loader::LookupHit,
    ph_box: loader::LookupHit,
    pub(package) secret: loader::LookupHit,
    nd: lay::NicheDecls,
    short_own: Vector<u8>,
    short_ok: *const u8,
    pub(package) clos_sfx: String,
    pub(package) clos_ids: Vector<NodeId>,
    pub(package) subs: Vector<MSub>,
    subs_gen: u64,
    hidden: Vector<MSub>,
    pub(package) dyn_reqs: Vector<DynReq>,
    pub(package) wrap_reqs: Vector<WrapReq>,
    wrap_seen: Set<u64>,
    pub(package) pack_reqs: Vector<WrapReq>,
    pack_seen: Set<u64>,
    pub(package) macro_on: bool,
    pat_params: bool,
    um_slot: Vector<u32>,
    used_types: Vector<u64>,
    used_syms: Vector<u64>,
    pub(package) tn_key: Vector<u64>,
    pub(package) tn_row: Vector<u32>,
    pub(package) tn_on: bool,
    pub(package) vec_regs: bool,
    pub(package) vec_reg_bytes: u64,
    tn_seen: Vector<u64>,
    tn_pre: Vector<u64>,
    tn_memo: Map<u64, u64>,
    tn_buf: String,
    ptr_depth: u32,
    arr_const: bool,
    pub(package) type_depth: u32,
    seg_depth: u32,
    own_top: bool,
    fp_bufs: Vector<String>,
    pub(package) mark_ctx: i64,
    pub(package) last_method_def: DefId,
    pub(package) agg_on: bool,
    pub(package) agg_reqs: Vector<AggReq>,
    agg_seen: Map<u64, u64>,
    pub(package) sh_on: bool,
    pub(package) sh_agg_k: Vector<u64>,
    base: *const Mangler,
    shared: bool,
    own_built: Vector<bool>,
    own_idx: Map<u64, u64>,
    pin_built: Vector<bool>,
    pin_idx: Map<u64, u64>,
    ovl_memo: Map<u64, u64>,
    miss_memo: Set<u64>,
    conf_memo: Map<u64, u64>,
    free_memo: Map<u64, u64>,
    ext_built: bool,
    ext_rows: Vector<u64>,
    ext_head: Map<u64, u32>,
    ext_next: Vector<u32>,
    last_edge: u64,
    pub(package) no_edges: bool,
    pub(package) rec_on: bool,
    pub(package) mlog: Vector<u64>,
    pub(package) rec: Vector<RecEv>,
    pub(package) fn_pred: *const Set<u64>,
    pub(package) fn_seen: Set<u64>,
    pub(package) fn_dem: Vector<DefId>,
    pub(package) rec_dups: Set<u64>,
    pub(package) lay: lay::Svc,
    zmemo: Map<u64, u64>,
    zenv: Vector<lay::LayoutEnv>,
    lib_names: arc::Arc<Set<str<'static>>>,
    esc_seen: Vector<u64>,
    pfx_own: String,
    pfx_off_own: Vector<u32>,
    pfx_bytes: *const u8,
    pfx_at: *const u32,
    dyn_seen: Set<u64>,
    dyn_memo: Map<u64, bool>,
}

pub(package) fn x_alias(p: &loader::Package, d: DefId, out: &mut String, st: usize) {
    if !p.extern_item_scoped(d) {
        return;
    }
    let nm = String::from_str(out.as_str().slice(st, out.len()));
    out.truncate(st);
    x_token(&nm, out);
}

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

/// Replay event kinds logged pre-dedup (`rec_on`) so incremental builds can replay module side effects.
pub(package) const RK_CHUNK: u8 = 1;
pub(package) const RK_ENV: u8 = 2;
pub(package) const RK_AUX: u8 = 3;
pub(package) const RK_EFWD: u8 = 4;
pub(package) const RK_EDEF: u8 = 5;
pub(package) const RK_DEMAND: u8 = 6;
pub(package) const RK_GLUE: u8 = 7;
pub(package) const RK_STAT: u8 = 8;
pub(package) const RK_EXT: u8 = 9;
pub(package) const RK_DYNREQ: u8 = 10;
pub(package) const RK_DYNTAB: u8 = 11;
pub(package) const RK_TI: u8 = 12;
pub(package) const RK_BLK: u8 = 13;
pub(package) const RK_AGG: u8 = 14;
pub(package) const RK_MDYN: u8 = 15;
pub(package) const RK_EDGE: u8 = 16;
pub(package) const RK_MAIN: u8 = 17;
pub(package) const RK_ZST: u8 = 18;
pub(package) const RK_HEDGE: u8 = 19;
pub(package) const RK_TNEED: u8 = 20;
pub(package) const RK_WRAP: u8 = 21;
pub(package) const RK_PACK: u8 = 22;
pub(package) const RK_FNREF: u8 = 23;
pub(package) const RK_CA: u8 = 24;
const ESC_SLOTS: usize = 4096;
const EXT_END: u32 = 0xFFFFFFFFu32;
pub(package) const CTX_INST: i64 = 0x10000;

const fn fnv_more(h: u64, s: str) u64 {
    let mut x = h;
    for k in 0..s.len() {
        x = (x ^ s.byte_at(k) as u64).wrapping_mul(0x100000001b3u64);
    }
    return x;
}

/// Replayable emitter side-effect event recorded during TU emission and stored in `.tu_cache` so
/// cache hits reconstruct identical C type/symbol/vtable declarations without re-emitting bodies.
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
    pub(package) const fn blank(kind: u8) RecEv {
        return RecEv { kind: kind };
    }
}

/// Queued generic aggregate instantiation (`it` under active substitutions `subs`) awaiting C
/// struct/enum definition emission in topological dependency order.
pub(package) struct AggReq {
    pub(package) pm: ModuleId,
    pub(package) it: TyInstance,
    pub(package) subs: Vector<MSub>,
}

/// Queued `dyn` fat-pointer type (`pm`, `t`) awaiting C struct and vtable layout emission.
pub(package) struct DynReq {
    pub(package) pm: ModuleId,
    pub(package) t: TypeId,
}

/// Queued fixed-array C wrapper struct (`struct _sc_arr_<h> { elem v[N]; }`) needed when arrays
/// pass by value or return in C11.
pub(package) struct WrapReq {
    pub(package) h: u64,
    pub(package) elem: String,
    pub(package) body: String,
}

/// Generic parameter binding on the mangler substitution stack.
/// `lim` caps visible earlier frames when resolving `at` so payloads never see their own or later frames.
pub(package) struct MSub {
    pub(package) pnode: NodeId,
    pub(package) at: TypeId,
    pub(package) lim: u32,
    pub(package) pm: ModuleId,
    pub(package) am: ModuleId,
}

pub(package) fn subs_copy(v: &Vector<MSub>) Vector<MSub> {
    let mut out = Vector::<MSub>::new();
    out.reserve(v.len());
    for i in 0..v.len() {
        out.push(*v.at(i));
    }
    return out;
}

extend Mangler {
    /// Ownership: `pkg` must remain valid and immutable for the lifetime of the returned mangler.
    pub(package) fn new(pkg: *const loader::Package) Mangler {
        // Safety: caller guarantees `pkg` is a valid immutable `Package` outliving `Mangler`.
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

    /// Clone a lightweight worker mangler sharing `proto`'s immutable lookup tables (`prepare_shared`).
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

    pub(package) fn swap_escapes(self: &mut Self, v: &mut Vector<u64>) {
        let mine = replace(&mut self.esc_seen, Vector::<u64>::new());
        self.esc_seen = replace(v, mine);
    }

    pub(package) fn swap_layout(self: &mut Self, s: &mut lay::Svc) {
        let mine = replace(&mut self.lay, lay::Svc::new(self.pkg));
        self.lay = replace(s, mine);
    }

    /// Pre-populate owner and extend indices so parallel worker manglers (`new_like`) can share them read-only.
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
        // Safety: caller guarantees `pkg` is a valid immutable `Package` outliving `Mangler`.
        let pk = unsafe &*pkg;
        return Mangler {
            pkg: pkg,
            mangle: mangle,
            ph_global: ph_global,
            ph_box: ph_box,
            secret: secret_decl(pk),
            nd: nd,
            subs_gen: 1,
            vec_regs: simd_enabled(pk),
            vec_reg_bytes: vec_reg_bytes(pk.features),
            mark_ctx: -1,
            last_method_def: DefId { module: 0, node: NODE_NONE },
            last_edge: 0xFFFFFFFFFFFFFFFFu64,
            lay: lay::Svc::new(pkg),
            lib_names: lib_names,
        };
    }

    fn owner_of(self: &mut Self, m: ModuleId, fnode: NodeId) u64 {
        let t = if self.base != null {
            self.base
        } else {
            self.own_build(m);
            self as *const Mangler
        };
        // Safety: `self.base` (when non-null) points to a frozen `prepare_shared` prototype outliving `self`.
        return switch unsafe (*t).own_idx.get(&skey_mix(0, m as u64 << 32 | fnode as u64)) {
            Some(v) => *v,
            None => 0u64,
        };
    }

    fn own_build(self: &mut Self, m: ModuleId) {
        if self.own_built.len() == 0 {
            self.own_built.resize_default(self.p().modules.len());
        }
        if !self.own_built[m as usize] {
            self.own_built.set(m as usize, true);
            let a = self.p().module_ast_const(m);
            let items = a.at_const(a.root).as_data.program.items;
            for i in 0..items.len {
                let iid = a.list(items)[i as usize];
                let k = a.at_const(iid).kind;
                if k == NodeKind::NODE_EXTEND {
                    let ms = a.ext(iid).extend_def.items;
                    for j in 0..ms.len {
                        let mid = a.list(ms)[j as usize];
                        self.own_idx.insert(skey_mix(0, m as u64 << 32 | mid as u64), iid as u64 << 32);
                    }
                } else if k == NodeKind::NODE_INTERFACE {
                    let ms = a.ext(iid).interface_def.items;
                    for j in 0..ms.len {
                        let mid = a.list(ms)[j as usize];
                        self.own_idx.insert(skey_mix(0, m as u64 << 32 | mid as u64), iid);
                    }
                }
            }
        }
    }

    const fn p<'a>(self: &Self) &'a loader::Package {
        // Safety: `Mangler::new` requires `self.pkg` to outlive `self` as a valid immutable `Package`.
        return unsafe &*self.pkg;
    }

    pub(package) const fn subs_gen(self: &Self) u64 {
        return self.subs_gen;
    }

    pub(package) fn push_sub(self: &mut Self, pm: ModuleId, pnode: NodeId, am: ModuleId, at: TypeId) {
        let lim = self.subs.len() as u32;
        self.subs.push(MSub { pm: pm, pnode: pnode, am: am, at: at, lim: lim });
        self.subs_gen += 1;
    }
    pub(package) fn push_generics(self: &mut Self, pm: ModuleId, gens: NodeList, am: ModuleId, it: &TyInstance) usize {
        let a = self.p().module_ast_const(pm);
        let mut n: u32 = 0;
        while n < gens.len && n as u8 < it.n {
            self.push_sub(pm, a.list(gens)[n as usize], am, it.args[n as usize]);
            n += 1;
        }
        return n as usize;
    }
    pub(package) fn push_closure_subs(self: &mut Self, am: ModuleId, y: &Ty) usize {
        if !y.fn_inst() {
            return 0;
        }
        let it = *self.p().module_ast_const(am).instance(y.as_data.fnp.sig);
        let mut pbuf: [NodeId; 8] = [[0] = NODE_NONE];
        let np = self.p().module_ast_const(it.module).fn_enclosing_generics(it.decl, &mut pbuf);
        let lim = self.subs.len() as u32;
        let mut n: u32 = 0;
        while n < np && n < it.n as u32 {
            self.subs.push(MSub { pm: it.module, pnode: pbuf[n as usize], am: am, at: it.args[n as usize], lim: lim });
            n += 1;
        }
        if n != 0 {
            self.subs_gen += 1;
        }
        return n as usize;
    }
    pub(package) fn push_msub(self: &mut Self, sb: MSub) {
        self.subs.push(sb);
        self.subs_gen += 1;
    }
    pub(package) fn pop_subs(self: &mut Self, n: usize) {
        self.subs.truncate(self.subs.len() - n);
        self.subs_gen += 1;
    }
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
    pub(package) fn clear_subs(self: &mut Self) {
        self.subs.truncate(0);
        self.subs_gen += 1;
    }

    pub(package) fn fold_cexpr(self: &Self, pm: ModuleId, t: TypeId, out_val: &mut i64, bt: &mut BuiltinType) bool {
        return self.fold_cexpr_d(pm, t, out_val, bt, 0, self.subs.len());
    }
    pub(package) fn fold_cval_at(
        self: &Self,
        am: ModuleId,
        at: TypeId,
        out_val: &mut i64,
        bt: &mut BuiltinType,
        lim: usize,
    ) bool {
        let l = lim.min(self.subs.len());
        let y = *self.p().module_ast_const(am).type_at(at);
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
            let by = *self.p().module_ast_const(sb.am).type_at(sb.at);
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
        let y = *a.type_at(t);
        let l = *a.const_lin_at(y.as_data.inst);
        let mut v = l.k;
        for i in 0..l.n {
            let c = l.c[i as usize];
            if c.is_zero() {
                continue;
            }
            let pd = l.p[i as usize];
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
                let by = *self.p().module_ast_const(rm).type_at(rt);
                if by.kind == TypeKind::TYPE_CONST {
                    bv = by.as_data.value;
                    bb = by.cbt();
                    got = true;
                } else if by.kind == TypeKind::TYPE_CONST_EXPR {
                    if self.fold_cexpr_d(rm, rt, &mut bv, &mut bb, depth + 1, env) {
                        got = true;
                    }
                }
            }
            if !got {
                let pa = self.p().module_ast_const(pd.module);
                if pa.at_const(pd.node).kind == NodeKind::NODE_CONST && self.p().cir != null {
                    // Safety: non-null `Package.cir` points to the live const interpreter during emission.
                    let cev = unsafe &mut *(self.p().cir as *mut iri::Interp);
                    let cv = cev.eval(pd.module, pa.at_const(pd.node).as_data.const_def.value);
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

    /// Resolve `(pm, t)` through the active substitution stack into concrete `(rm, rt)`, or return false.
    pub(package) fn resolve(self: &Self, pm: ModuleId, t: TypeId, rm: &mut ModuleId, rt: &mut TypeId) bool {
        let mut env: usize = 0;
        return self.resolve_from(pm, t, rm, rt, 0, self.subs.len(), &mut env);
    }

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

    /// Temporarily hide substitution frames at `env..` while spelling a non-concrete resolved payload;
    /// restore with `unhide(h0)`.
    pub(package) fn hide_from(self: &mut Self, env: usize, rm: ModuleId, rt: TypeId) usize {
        let h0 = self.hidden.len();
        if env < self.subs.len() && !self.p().module_ast_const(rm).type_concrete(rt) {
            for i in env..self.subs.len() {
                self.hidden.push(*self.subs.at(i));
            }
            self.subs.truncate(env);
            self.subs_gen += 1;
        }
        return h0;
    }

    pub(package) fn unhide(self: &mut Self, h0: usize) {
        for i in h0..self.hidden.len() {
            self.subs.push(*self.hidden.at(i));
        }
        if h0 < self.hidden.len() {
            self.subs_gen += 1;
        }
        self.hidden.truncate(h0);
    }

    pub(package) fn ground(self: &mut Self, pm: ModuleId, t: TypeId, dm: ModuleId, out: &mut TypeId) bool {
        return self.ground_l(pm, t, dm, self.subs.len(), out, 0);
    }

    /// Materialize `(pm, t)` under the first `lim` substitution frames into destination AST pool `dm`.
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
        let y = *pa.type_at(t);
        if pa.type_concrete(t) {
            // Safety: `da` is `dm`'s valid AST pool; `ground_l` runs only in serial interning contexts.
            let mut r0 = unsafe (*da).reintern(pa, t);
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
            let mut by = y;
            by.qualifier = by.qualifier & ~TQ_PAT;
            by.as_data.pat.slot = TYPE_NONE;
            let mut b = TYPE_NONE;
            if !self.ground_ty(pm, TYPE_NONE, by, dm, lim, &mut b, depth) {
                return false;
            }
            let p = *pa.type_at(y.pat());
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
            // Safety: `da` is `dm`'s valid mutable AST pool during serial type grounding.
            let dar = unsafe &mut *da;
            if np.as_data.arr.len != TYPE_NONE {
                let hy = *dar.type_at(np.as_data.arr.len);
                if let Some(v) = pat_hi_incl(&np, &hy, lay::target_for(self.p().arch).ptr == 4) {
                    np.as_data.arr.len = dar.const_value(cval_bits(v), hy.cbt());
                    np.qualifier = np.qualifier & ~PK_HI_EXCL;
                }
            }
            let pt = dar.intern_type(np);
            *out = dar.with_pat(b, pt);
            return true;
        }
        return self.ground_ty(pm, t, y, dm, lim, out, depth);
    }

    fn ground_ty(self: &Self, pm: ModuleId, t: TypeId, y: Ty, dm: ModuleId, lim: usize, out: &mut TypeId, depth: u32) bool {
        let pa = self.p().module_ast_const(pm);
        let da = self.p().module_ast_ptr(dm);
        if t == TYPE_NONE && (y.kind == TypeKind::TYPE_BUILTIN || y.kind == TypeKind::TYPE_ENUM) {
            // Safety: `da` is `dm`'s valid mutable AST pool during serial type grounding.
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
            // Safety: `da` is `dm`'s valid mutable AST pool during serial type grounding.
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
                // Safety: `da` is `dm`'s valid mutable AST pool during serial type grounding.
                *out = unsafe (*da).intern_array(y.kind, e, lt);
                return true;
            }
            let mut nt = y;
            nt.as_data.elem = e;
            // Safety: `da` is `dm`'s valid mutable AST pool during serial type grounding.
            *out = unsafe (*da).intern_type(nt);
            return true;
        }
        if y.kind == TypeKind::TYPE_INSTANCE || y.kind == TypeKind::TYPE_ASSOC || y.kind == TypeKind::TYPE_DYN || y.fn_sig() || y.fn_inst() {
            let mut it = *pa.instance(y.rec());
            if y.kind == TypeKind::TYPE_DYN && it.decl == NODE_NONE {
                return false;
            }
            for i in 0..it.n {
                let mut g = TYPE_NONE;
                if !self.ground_l(pm, it.args[i as usize], dm, lim, &mut g, depth + 1) {
                    return false;
                }
                it.args[i as usize] = g;
            }
            if y.kind == TypeKind::TYPE_ASSOC {
                return self.p().assoc_norm(dm, &it, out, depth + 1);
            }
            // Safety: `da` is `dm`'s valid mutable AST pool during serial type grounding.
            let dar = unsafe &mut *da;
            *out = if y.fn_sig() {
                dar.intern_sig_rec(&it, y.qualifier)
            } else if y.fn_inst() {
                dar.intern_closure_inst(y.module, y.as_data.fnp.decl, it.decl, it.args[0..it.n as usize])
            } else if y.kind == TypeKind::TYPE_DYN {
                dar.intern_dyn(it.module, it.decl, it.args[0..it.n as usize], y.qualifier)
            } else {
                let r0 = dar.intern_instance(it.module, it.decl, it.args[0..it.n as usize]);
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

    pub(package) fn zclass(self: &mut Self, pm: ModuleId, t: TypeId) u64 {
        let memoable = self.subs.len() == 0;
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
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut v: u64 = 1;
        if y.kind == TypeKind::TYPE_NEVER || y.kind == TypeKind::TYPE_BUILTIN && y.builtin() == BuiltinType::BT_VOID {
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

    pub(package) fn layout_sub(self: &mut Self, pm: ModuleId, t: TypeId) lay::Layout {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return lay::Layout { ok: false, unbound: true };
        }
        return self.layout_at(rm, rt, env);
    }

    fn layout_at(self: &mut Self, rm: ModuleId, rt: TypeId, env: usize) lay::Layout {
        if env == 0 || self.p().module_ast_const(rm).type_concrete(rt) {
            return self.lay.layout(rm, rt);
        }
        self.zenv.clear();
        self.zenv.reserve(env);
        for i in 0..env {
            let sb = self.subs.at(i);
            let mut fr = lay::LayoutEnv { pmod: sb.pm, argm: sb.am, n: 1 };
            fr.params[0] = sb.pnode;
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
        let mut g = TYPE_NONE;
        if !r.ok && self.ground(rm, rt, rm, &mut g) {
            return self.lay.layout(rm, g);
        }
        return r;
    }

    pub(package) fn is_zst(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        if t == TYPE_NONE || self.macro_on {
            return false;
        }
        let k = self.p().module_ast_const(pm).type_at(t).kind;
        if k == TypeKind::TYPE_BUILTIN || k == TypeKind::TYPE_POINTER || k == TypeKind::TYPE_REFERENCE || k == TypeKind::TYPE_FUNCTION || k == TypeKind::TYPE_DYN {
            return false;
        }
        return (self.zclass(pm, t) & 2) != 0;
    }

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

    pub(package) fn pat_bounds(
        self: &Self,
        pm: ModuleId,
        p: TypeId,
        lo: &mut i128,
        hi: &mut i128,
        has_lo: &mut bool,
        has_hi: &mut bool,
    ) bool {
        let y = *self.p().module_ast_const(pm).type_at(p);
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

    fn variant_segment(self: &Self, pm: ModuleId, y: &Ty, out: &mut String) {
        if y.has_pat() && !(self.own_top && self.seg_depth == 1) {
            let a = self.p().module_ast_const(pm);
            out.push_str("_v");
            out.push_u64(a.type_at(a.type_at(y.pat()).as_data.arr.elem).as_data.value as u64);
        }
    }

    fn pat_segment(self: &Self, pm: ModuleId, p: TypeId, out: &mut String) bool {
        let (mut lo, mut hi, mut has_lo, mut has_hi) = (i128::zero(), i128::zero(), false, false);
        if !self.pat_bounds(pm, p, &mut lo, &mut hi, &mut has_lo, &mut has_hi) {
            return false;
        }
        range_segment(lo, hi, has_lo, has_hi, out);
        return true;
    }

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
        return lay::range_niche(self.p(), y.builtin(), lo, hi, has_lo, has_hi);
    }

    fn variant_niche(self: &Self, pm: ModuleId, t: TypeId) lay::Niche {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(t);
        let v = a.type_at(a.type_at(y.pat()).as_data.arr.elem).as_data.value;
        let mut dm = y.module;
        let mut dn = y.as_data.decl;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *a.instance(y.as_data.inst);
            dm = it.module;
            dn = it.decl;
        }
        let da = self.p().module_ast_const(dm);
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
            let flip: u64 = pick(da.list(da.ext(dn).aggregate.members)[v as usize] == is, 0u64, 1u64);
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
        let mut v: i64 = 0;
        let mut bt = BuiltinType::BT_COUNT;
        if !self.fold_cval_at(pm, y.as_data.arr.len, &mut v, &mut bt, self.subs.len()) || v < 0 || v > 0xFFFFFFFFi64 {
            return -1;
        }
        return v;
    }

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
        let y = *self.p().module_ast_const(pm).type_at(t);
        if y.kind == TypeKind::TYPE_ASSOC {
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
            let it = *self.p().module_ast_const(pm).instance(y.as_data.inst);
            let da = self.p().module_ast_const(it.module);
            if da.at_const(it.decl).kind == NodeKind::NODE_STRUCT && da.ext_agg(it.decl).is_generative {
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

    pub(package) fn short_table(self: &mut Self) *const u8 {
        if self.short_ok != null {
            return self.short_ok;
        }
        let p = self.p();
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

    pub(package) fn share_short(self: &mut Self, from: &mut Mangler) {
        self.short_ok = from.short_table();
        self.pfx_bytes = from.pfx_bytes;
        self.pfx_at = from.pfx_at;
    }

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

    pub(package) const fn um_w(self: &Self) usize {
        return (self.p().modules.len() + 63) / 64;
    }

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

    pub(package) fn sh_merge_um(self: &mut Self, o: &mut Mangler, m: u64) {
        let r0 = self.um_row(m) as u32;
        self.tn_take(o, r0, r0 + 1);
        self.um_or_row(o, r0 as usize);
    }

    fn um_or_row(self: &mut Self, o: &Mangler, r: usize) {
        if let Some(src) = o.um_at(r) {
            let dst = self.um_take(r);
            for k in 0..self.um_w() {
                self.used_types.set(dst + k, self.used_types[dst + k] | o.used_types[src + k]);
                self.used_syms.set(dst + k, self.used_syms[dst + k] | o.used_syms[src + k]);
            }
        }
    }

    fn tn_take(self: &mut Self, o: &Mangler, lo: u32, hi: u32) {
        for i in 0..o.tn_key.len() {
            let r = o.tn_row[i];
            if r >= lo && r < hi {
                self.tn_key.push(o.tn_key[i]);
                self.tn_row.push(r);
            }
        }
    }

    pub(package) fn sh_merge_inst(self: &mut Self, o: &Mangler) {
        let n0 = self.p().modules.len() as u32;
        self.tn_take(o, n0, 2 * n0 + 1);
        for r in n0 as usize..o.um_slot.len() {
            self.um_or_row(o, r);
        }
    }

    pub(package) const fn um_word(self: &Self, src: u64, k: usize, ty: bool) u64 {
        return switch self.um_at(self.um_row(src)) {
            Some(i) => pick(ty, self.used_types[i + k], self.used_syms[i + k]),
            None => 0u64,
        };
    }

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

    pub(package) fn need_ty(self: &mut Self, pm: ModuleId, t: TypeId) {
        if !self.tn_on || self.no_edges || t == TYPE_NONE {
            return;
        }
        let y = *self.p().module_ast_const(pm).type_at(t);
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

    pub(package) fn def_key(self: &mut Self, pm: ModuleId, t: TypeId) u64 {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return 0;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_ARRAY {
            let h0 = self.hide_from(env, rm, rt);
            let k = self.def_key(rm, y.as_data.arr.elem);
            self.unhide(h0);
            return k;
        }
        if y.kind == TypeKind::TYPE_SIMD {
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
            let has_caps = switch self.p().module_ast_const(y.module).closure_fact_ref(y.as_data.decl) {
                Some(cf) => cf.ncaps != 0,
                None => false,
            };
            if !has_caps {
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
        let h0 = self.hide_from(env, rm, rt);
        let agg = self.agg_on;
        let ne = self.no_edges;
        self.agg_on = false;
        self.no_edges = true;
        let mut nm = replace(&mut self.tn_buf, String::new());
        nm.clear();
        let mut ok = true;
        if y.kind == TypeKind::TYPE_INSTANCE {
            let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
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

    fn decl_key(self: &mut Self, m: ModuleId, decl: NodeId) u64 {
        if self.p().module_ast_const(m).ext_agg(decl).is_extern {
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
                self.qualified(m, self.p().module_ast_const(m).ext_name(decl), &mut nm);
                self.no_edges = ne;
                let h9 = fnv(&nm);
                self.tn_buf = nm;
                self.tn_memo.insert(key, h9);
                h9
            },
        };
    }

    pub(package) fn owner_dep(self: &mut Self, pm: ModuleId, t: TypeId) i32 {
        let mut rm = pm;
        let mut rt = t;
        if !self.resolve(pm, t, &mut rm, &mut rt) {
            return -1;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return y.module;
        }
        if y.kind == TypeKind::TYPE_INSTANCE {
            return self.p().module_ast_const(rm).instance(y.as_data.inst).module;
        }
        if y.kind == TypeKind::TYPE_ARRAY {
            return self.owner_dep(rm, y.as_data.arr.elem);
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            switch self.p().module_ast_const(y.module).closure_fact_ref(y.as_data.decl) {
                Some(cf) => {
                    if cf.ncaps != 0 {
                        return y.module;
                    }
                },
                None => {},
            }
        }
        return -1;
    }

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

    fn spell_edge(self: &mut Self, m: ModuleId) {
        let ty = self.type_depth != 0;
        let enc = pick(ty, m | 0x8000, m);
        if !self.no_edges && (ty || self.seg_depth == 0) {
            self.mark_used(enc);
        }
    }

    pub(package) fn modpfx(self: &mut Self, m: ModuleId, out: &mut String) {
        self.spell_edge(m);
        if !self.mangle && !self.p().is_rt(m) && !self.p().prelude_dep(m as usize) || self.p().modules.at(m as usize).prelude {
            return;
        }
        let _ = self.short_table();
        // Safety: `short_table()` initializes `pfx_at` (len = modules + 1) and `pfx_bytes` for all `m`.
        let lo = (unsafe self.pfx_at[m as usize]) as usize;
        let hi = (unsafe self.pfx_at[m as usize + 1]) as usize;
        if lo < hi {
            out.push_str(unsafe str::from_raw(self.pfx_bytes + lo, hi - lo));
        }
    }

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

    const fn shadows(self: &Self, m: ModuleId) bool {
        return self.p().idx().shadow.len() != 0 && !self.p().modules.at(m as usize).prelude && !self.p().is_rt(m);
    }

    fn shadowed(self: &Self, w: str) bool {
        let s = self.p().idx().syms.find(w);
        return s != loader::SYM_NONE && self.p().idx().shadow.contains(&s);
    }

    fn prelude_stem(self: &Self, w: str) bool {
        for i in 0..BuiltinType::BT_COUNT as i32 {
            if bt_name(i as BuiltinType) == w {
                return true;
            }
        }
        let s = self.p().idx().syms.find(w);
        return s != loader::SYM_NONE && self.p().idx().pl_stems.contains(&s);
    }

    pub(package) fn field_ident(self: &mut Self, m: ModuleId, fid: NodeId, out: &mut String) {
        let a = self.p().module_ast_const(m);
        if a.has_member_pins && self.sym_override(m, fid, out) {
            return;
        }
        self.ident(m, a.at_const(a.at_const(fid).as_data.field.name).as_data.name.text, out);
    }

    pub(package) fn c_ident(self: &mut Self, m: ModuleId, s: tok::Span, out: &mut String) {
        let src = self.p().modules.at(m as usize).source.as_str();
        let txt = src.slice(s.start as usize, s.end as usize);
        out.push_str(txt);
        if c_keyword(txt) {
            out.push_str("_");
        }
    }

    pub(package) fn qualified(self: &mut Self, owner: ModuleId, name_node: NodeId, out: &mut String) {
        let st = out.len();
        self.modpfx(owner, out);
        let bare = out.len() == st;
        let s = self.p().module_ast_const(owner).at_const(name_node).as_data.name.text;
        self.ident(owner, s, out);
        if bare {
            self.lib_escape(out, st);
        }
    }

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

    pub(package) fn closure_sym_ty(self: &mut Self, pm: ModuleId, y: &Ty, out: &mut String) bool {
        let st = out.len();
        self.closure_sym_base(y.module, y.as_data.decl, out);
        if y.fn_inst() {
            let it = *self.p().module_ast_const(pm).instance(y.as_data.fnp.sig);
            for i in 0..it.n {
                out.push_str("__");
                if !self.type_m(pm, it.args[i as usize], out) {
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

    pub(package) fn closure_sym(self: &mut Self, m: ModuleId, id: NodeId, out: &mut String) {
        if !Ast::in_body(id) {
            let ct = self.p().module_ast_const(m).type_of(id);
            if ct != TYPE_NONE {
                let cy = *self.p().module_ast_const(m).type_at(ct);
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

    pub(package) fn type_m(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        self.seg_depth += 1;
        let r = self.type_m_i(pm, t, out);
        self.seg_depth -= 1;
        return r;
    }

    pub(package) fn type_name(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        self.type_depth += 1;
        let top = self.own_top;
        self.own_top = self.seg_depth == 0;
        let r = self.type_m(pm, t, out);
        self.own_top = top;
        self.type_depth -= 1;
        return r;
    }

    // Append the canonical C-safe mangled spelling of type `(pm, t)` to `out`.
    // Resolves active generic substitutions, normalizes pattern/const-generic/SIMD/function/dyn
    // encodings deterministically (hash-independent), and returns false if an unresolved type remains.
    fn type_m_i(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            out.push_str(bt_name(y.builtin()));
            return !y.has_pat() || self.pat_segment(pm, y.pat(), out);
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            let nm = self.p().module_ast_const(y.module).ext_name(y.as_data.decl);
            self.qualified(y.module, nm, out);
            self.variant_segment(pm, &y, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_POINTER || y.kind == TypeKind::TYPE_REFERENCE {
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
            let it = *a.instance(y.as_data.inst);
            let ok = self.inst_name(pm, &it, out);
            self.variant_segment(pm, &y, out);
            return ok;
        }
        if y.is_vec() {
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
            let nr = a.sig_len(&y, true);
            let np = a.sig_len(&y, false);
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
                    a.sig_at(&y, true, i)
                } else {
                    a.sig_at(&y, false, i - nr)
                };
                if !self.type_m(pm, st, out) {
                    return false;
                }
            }
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let cf = self.p().module_ast_const(y.module).closure_fact_ref(y.as_data.decl);
            let is_clos = switch cf {
                Some(c) => c.is_closure,
                None => false,
            };
            if is_clos {
                return self.closure_sym_ty(pm, &y, out);
            }
            if cf.is_none() && self.p().module_ast_const(y.module).at_const(y.as_data.decl).kind == NodeKind::NODE_FUNCTION {
                self.qualified(y.module, self.p().module_ast_const(y.module).ext_name(y.as_data.decl), out);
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
            let l = *a.const_lin_at(y.as_data.inst);
            out.push_str("_E");
            push_i128_limbs(out, &l.k);
            for i in 0..l.n {
                out.push_str("_");
                push_i128_limbs(out, &l.c[i as usize]);
                out.push_str("_P");
                let pa = self.p().module_ast_const(l.p[i as usize].module);
                self.ident(
                    l.p[i as usize].module,
                    pa.at_const(pa.ext_name(l.p[i as usize].node)).as_data.name.text,
                    out,
                );
            }
            out.push_str("_D");
            push_i128_limbs(out, &l.div);
            return true;
        }
        if y.kind == TypeKind::TYPE_GENERIC || y.kind == TypeKind::TYPE_ASSOC {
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
            let da = self.p().module_ast_const(y.module);
            out.push_str("o");
            self.ident(
                y.module,
                da.at_const(da.at_const(y.as_data.decl).as_data.type_alias.name).as_data.name.text,
                out,
            );
            return true;
        }
        out.push_str("v");
        return true;
    }

    fn generic_param_name(self: &mut Self, y: &Ty, out: &mut String) {
        let da = self.p().module_ast_const(y.module);
        self.ident(y.module, da.at_const(da.ext_name(y.as_data.decl)).as_data.name.text, out);
    }

    pub(package) const fn is_default_arg(self: &Self, dm: ModuleId, dn: NodeId, i: u32, am: ModuleId, at: TypeId) bool {
        let y = *self.p().module_ast_const(am).type_at(at);
        let da = self.p().module_ast_const(dm);
        let gens = da.ext(dn).aggregate.generics;
        if y.kind != TypeKind::TYPE_STRUCT || i >= gens.len {
            return false;
        }
        let d = da.ext(da.list(gens)[i as usize]).generic_param.default_type;
        if d == NODE_NONE {
            return false;
        }
        let r = da.resolution_def(d);
        return r.node == y.as_data.decl && r.module == y.module;
    }

    pub(package) const fn is_global(self: &Self, pm: ModuleId, t: TypeId) bool {
        let y = *self.p().module_ast_const(pm).type_at(t);
        return y.kind == TypeKind::TYPE_STRUCT && y.module == self.ph_global.mid && y.as_data.decl == self.ph_global.node;
    }

    pub(package) fn dyn_stem(self: &mut Self, pm: ModuleId, dy: &Ty, out: &mut String) bool {
        self.seg_depth += 1;
        let r = self.dyn_stem_i(pm, dy, out);
        self.seg_depth -= 1;
        return r;
    }

    fn dyn_stem_i(self: &mut Self, pm: ModuleId, dy: &Ty, out: &mut String) bool {
        let a = self.p().module_ast_const(pm);
        let it = *a.instance(dy.as_data.inst);
        if it.decl == NODE_NONE {
            out.push_str("dyn");
            return self.type_m(pm, it.args[0], out);
        }
        let da = self.p().module_ast_const(it.module);
        self.qualified(it.module, da.ext_name(it.decl), out);
        return self.args_m(pm, &it, it.n, out);
    }

    pub(package) fn args_m(self: &mut Self, pm: ModuleId, it: &TyInstance, n: u8, out: &mut String) bool {
        for i in 0..n {
            out.push_str("__");
            if !self.type_m(pm, it.args[i as usize], out) {
                return false;
            }
        }
        return true;
    }
    fn fn_ptr_ctype(self: &mut Self, pm: ModuleId, y: &Ty, decl: str, out: &mut String) bool {
        let sm = pick(y.fn_sig(), pm, y.module);
        let fa = self.p().module_ast_const(sm);
        let cf = fa.closure_fact_ref(y.as_data.decl);
        let cn = self.push_closure_subs(pm, y);
        let nr = sig_len(fa, y, cf, true);
        let rty = if nr == 1 {
            sig_ty(fa, y, cf, true, 0)
        } else {
            TYPE_NONE
        };
        if nr > 1 || nr == 1 && self.arr_result(sm, rty) {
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

    fn fn_ptr_decl(
        self: &mut Self,
        sm: ModuleId,
        fa: &Ast,
        y: &Ty,
        cf: Option<&ClosureFact>,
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

    pub(package) fn sym_override(self: &mut Self, m: ModuleId, owner: NodeId, out: &mut String) bool {
        if self.pin_built.len() == 0 {
            self.pin_built.resize_default(self.p().modules.len());
        }
        let a = self.p().module_ast_const(m);
        if !self.pin_built[m as usize] {
            self.pin_built.set(m as usize, true);
            for i in 0..a.attrs.len() {
                let at = a.attrs.at(i);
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
        let at = a.attrs.at(ai as usize);
        let src = self.p().modules.at(m as usize).source.as_str();
        out.push_str(src.slice(at.str_span.start as usize, at.str_span.end as usize));
        return true;
    }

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
        let items = a.at_const(a.root).as_data.program.items;
        let mut n: i32 = 0;
        for i in 0..items.len {
            let iid = a.list(items)[i as usize];
            if a.at_const(iid).kind != NodeKind::NODE_EXTEND || a.ext(iid).extend_def.target_type == NODE_NONE || self.p().is_gen_tmpl_ext(
                m,
                iid,
            ) {
                continue;
            }
            let tg = self.ext_target(m, iid);
            if tg.module != tmod || tg.node != tdecl {
                continue;
            }
            let ms = a.ext(iid).extend_def.items;
            for j in 0..ms.len {
                let mid = a.list(ms)[j as usize];
                if a.at_const(mid).kind != NodeKind::NODE_FUNCTION {
                    continue;
                }
                let s2 = a.at_const(a.ext_name(mid)).as_data.name.text;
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

    fn iface_suffix(self: &mut Self, fm: ModuleId, fnode: NodeId, out: &mut String) bool {
        let ext = (self.owner_of(fm, fnode) >> 32) as NodeId;
        let a = self.p().module_ast_const(fm);
        if ext == NODE_NONE {
            return true;
        }
        let ity = a.ext(ext).extend_def.interface_type;
        if ity == NODE_NONE {
            return true;
        }
        let name = a.at_const(a.ext_name(fnode)).as_data.name.text;
        let src = self.p().modules.at(fm as usize).source.as_str();
        let ntxt = src.slice(name.start as usize, name.end as usize);
        if ntxt == "from" || ntxt == "try_from" {
            return true;
        }
        let tg = self.ext_target(fm, ext);
        if tg.node == NODE_NONE || self.overload_count(fm, tg.module, tg.node, fm, name) < 2 {
            return true;
        }
        let tr = a.resolution_def(ity);
        if tr.node == NODE_NONE {
            return true;
        }
        out.push_str("__");
        let inm = self.p().module_ast_const(tr.module).ext_name(tr.node);
        self.ident(tr.module, self.p().module_ast_const(tr.module).at_const(inm).as_data.name.text, out);
        if a.at_const(ity).kind != NodeKind::NODE_TYPE_PATH {
            return true;
        }
        let args = a.at_const(ity).as_data.type_path.args;
        for i in 0..args.len {
            let aid = a.list(args)[i as usize];
            if a.at_const(aid).kind == NodeKind::NODE_LIFETIME {
                continue;
            }
            let t = a.type_of(aid);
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

    pub(package) fn wide_int_info(self: &Self, m: ModuleId, t: TypeId) (u8, u32) {
        if t == TYPE_NONE {
            return (0, 0);
        }
        let a = self.p().module_ast_const(m);
        let y = *a.type_at(t);
        if y.kind != TypeKind::TYPE_INSTANCE {
            return (0, 0);
        }
        let it = *a.instance(y.as_data.inst);
        if it.n != 1 {
            return (0, 0);
        }
        let mut wm = m;
        let mut wt = it.args[0];
        if a.type_at(wt).kind != TypeKind::TYPE_CONST && !self.resolve(m, it.args[0], &mut wm, &mut wt) {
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
        let sp = da.at_const(da.ext_name(it.decl)).as_data.name.text;
        let n = self.p().modules.at(it.module as usize).source.as_str().slice(sp.start as usize, sp.end as usize);
        if n == "Int" {
            return (1, w as u32);
        }
        if n == "UInt" {
            return (2, w as u32);
        }
        return (0, 0);
    }

    pub(package) fn c128_kind(self: &Self, m: ModuleId, t: TypeId) u8 {
        let (k, w) = self.wide_int_info(m, t);
        return ast::pick(w == 128, k, 0u8);
    }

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
        // Safety: non-null `self.fn_pred` is a driver-owned read-only set valid during emission.
        if unsafe (*self.fn_pred).contains(&k) || self.fn_seen.contains(&k) {
            return;
        }
        self.fn_seen.insert(k);
        self.fn_dem.push(DefId { module: fm, node: fnode });
    }

    pub(package) fn fn_take(self: &mut Self, d: DefId) {
        let k = d.module as u64 << 32 | d.node as u64;
        if !self.fn_seen.contains(&k) {
            self.fn_seen.insert(k);
            self.fn_dem.push(d);
        }
    }

    /// Spell a `@simd_impl` backend entry symbol (`__sc_si_<isa>__<fn>`), keeping the ISA prefix
    /// stable regardless of which `std/simd/backend/<isa>*.spc` shard defines the entry.
    pub(package) fn simd_entry_sym(self: &mut Self, fm: ModuleId, fnode: NodeId, out: &mut String) bool {
        out.push_str("__sc_si_");
        let bn = tgt::isa(self.p().arch).simd_backend;
        if bn.len() != 0 && self.p().modules.at(fm as usize).backend {
            let a = self.p().module_ast_const(fm);
            let fname = a.at_const(a.ext_name(fnode)).as_data.name.text;
            self.fn_ref(fm, fnode);
            out.push_str(bn);
            out.push_str("__");
            self.c_ident(fm, fname, out);
            return true;
        }
        let tg = self.method_target(fm, fnode);
        return self.fn_sym(fm, fnode, tg, out);
    }

    pub(package) fn fn_sym(self: &mut Self, fm: ModuleId, fnode: NodeId, target: DefId, out: &mut String) bool {
        let st = out.len();
        if !self.p().module_ast_const(fm).ext(fnode).function.is_extern() {
            self.fn_ref(fm, fnode);
        }
        if self.sym_override(fm, fnode, out) {
            if !self.p().module_ast_const(fm).ext(fnode).function.is_extern() {
                self.spell_edge(fm);
            } else if !self.tracked_alloc(fm, out, st) {
                x_alias(self.p(), DefId { module: fm, node: fnode }, out, st);
            }
            return true;
        }
        let a = self.p().module_ast_const(fm);
        let fname = a.at_const(a.ext_name(fnode)).as_data.name.text;
        if a.ext(fnode).function.is_extern() {
            self.c_ident(fm, fname, out);
            if !self.tracked_alloc(fm, out, st) {
                x_alias(self.p(), DefId { module: fm, node: fnode }, out, st);
            }
            return true;
        }
        let src = self.p().modules.at(fm as usize).source.as_str();
        let ftxt = src.slice(fname.start as usize, fname.end as usize);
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
                let dn = self.p().module_ast_const(target.module).at_const(target.node);
                let nm = if dn.kind == NodeKind::NODE_TYPE_ALIAS {
                    dn.as_data.type_alias.name
                } else {
                    self.p().module_ast_const(target.module).ext_name(target.node)
                };
                self.ident(target.module, self.p().module_ast_const(target.module).at_const(nm).as_data.name.text, out);
            }
            out.push_str("__");
        }
        self.ident(fm, fname, out);
        if bare {
            self.lib_escape(out, st);
        }
        let params = a.ext(fnode).function.params;
        let is_conv = ftxt == "from" || ftxt == "try_from";
        if is_conv && target.node != NODE_NONE && params.len != 0 {
            if self.overload_count(fm, target.module, target.node, fm, fname) < 2 {
                return true;
            }
            let p0 = a.list(params)[0];
            let p0ty = a.type_of(a.at_const(p0).as_data.parameter.ty);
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

    fn spec_inst_name(self: &mut Self, fm: ModuleId, fnode: NodeId, target: DefId, out: &mut String) bool {
        let ext = (self.owner_of(fm, fnode) >> 32) as NodeId;
        if ext == NODE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(fm);
        let ed = a.ext_extend(ext);
        let pat = a.type_of(ed.target_type);
        if ed.generics.len != 0 || pat == TYPE_NONE || a.type_at(pat).kind != TypeKind::TYPE_INSTANCE {
            return false;
        }
        let it = *a.instance(a.type_at(pat).as_data.inst);
        if it.module != target.module || it.decl != target.node {
            return false;
        }
        return self.inst_name(fm, &it, out);
    }

    pub(package) fn method_target(self: &mut Self, m: ModuleId, fnode: NodeId) DefId {
        let ext = (self.owner_of(m, fnode) >> 32) as NodeId;
        if ext == NODE_NONE {
            return DefId { module: m, node: NODE_NONE };
        }
        return self.ext_target(m, ext);
    }

    pub(package) fn ext_target(self: &Self, m: ModuleId, ext: NodeId) DefId {
        let a = self.p().module_ast_const(m);
        let tn = a.ext(ext).extend_def.target_type;
        if tn == NODE_NONE {
            return DefId { module: m, node: NODE_NONE };
        }
        let d = a.resolution_def(tn);
        if d.node == NODE_NONE || self.p().module_ast_const(d.module).at_const(d.node).kind != NodeKind::NODE_TYPE_ALIAS {
            return d;
        }
        let y = *a.type_at(a.type_of(tn));
        if y.kind == TypeKind::TYPE_BUILTIN {
            return DefId { module: self.p().core_module, node: self.p().builtin_decl(y.builtin()) };
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            return DefId { module: y.module, node: y.as_data.decl };
        }
        let mut it = TyInstance {};
        if a.targs_of(a.type_of(tn), &mut it) {
            return DefId { module: it.module, node: it.decl };
        }
        return d;
    }

    pub(package) fn extend_of(self: &mut Self, m: ModuleId, fnode: NodeId) NodeId {
        return (self.owner_of(m, fnode) >> 32) as NodeId;
    }

    pub(package) fn in_interface(self: &mut Self, m: ModuleId, fnode: NodeId) NodeId {
        return (self.owner_of(m, fnode) & 0xFFFFFFFF) as NodeId;
    }

    pub(package) fn in_generic_extend(self: &Self, m: ModuleId, fnode: NodeId) bool {
        return self.p().module_ast_const(m).extend_arity(fnode) > 0;
    }

    pub(package) fn in_keyed_extend(self: &mut Self, m: ModuleId, fnode: NodeId) bool {
        let ext = (self.owner_of(m, fnode) >> 32) as NodeId;
        return ext != NODE_NONE && ext_keyed(self.p().module_ast_const(m), ext);
    }

    fn scan_iface_confs(self: &Self, iface: DefId, tgt: DefId, out: &mut Vector<DefId>) {
        out.clear();
        let x = self.p().idx();
        for m in 0..self.p().modules.len() {
            let a = self.p().module_ast_const(m as ModuleId);
            for i in x.mod_exts[m]..x.mod_exts[m + 1] {
                let e = x.exts[i as usize];
                let ed = a.ext_extend(e);
                if ed.interface_type == NODE_NONE {
                    continue;
                }
                let tr = a.resolution_def(ed.interface_type);
                if tr.module != iface.module || tr.node != iface.node {
                    continue;
                }
                let ok = if tgt.node != NODE_NONE {
                    let tg = a.resolution_def(ed.target_type);
                    ext_keyed(a, e) && tg.module == tgt.module && tg.node == tgt.node
                } else {
                    ext_blanket(a, a.type_of(ed.target_type), a, m as ModuleId, e) >= 0
                };
                if ok {
                    out.push(DefId { module: m as ModuleId, node: e });
                }
            }
        }
    }

    pub(package) fn keyed_confs(self: &mut Self, rm: ModuleId, rt: TypeId, iface: DefId, out: &mut Vector<DefId>) {
        out.clear();
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.p().core_module;
            it.decl = self.p().builtin_decl(y.builtin());
        } else if !self.p().module_ast_const(rm).targs_of(rt, &mut it) {
            return;
        }
        if it.decl != NODE_NONE {
            self.scan_iface_confs(iface, DefId { module: it.module, node: it.decl }, out);
        }
    }

    pub(package) fn blanket_confs(self: &mut Self, iface: DefId, out: &mut Vector<DefId>) {
        self.scan_iface_confs(iface, DefId { module: 0, node: NODE_NONE }, out);
    }

    pub(package) fn keyed_sym(self: &mut Self, m: ModuleId, fnode: NodeId, out: &mut String) bool {
        let ext = (self.owner_of(m, fnode) >> 32) as NodeId;
        let a = self.p().module_ast_const(m);
        let ed = a.ext_extend(ext);
        let pat = a.type_of(ed.target_type);
        if ext_blanket(a, pat, a, m, ext) < 0 {
            let outer = self.pat_params;
            self.pat_params = true;
            let ok = self.fn_sym(m, fnode, self.method_target(m, fnode), out);
            self.pat_params = outer;
            return ok;
        }
        let tr = a.resolution_def(ed.interface_type);
        if tr.node == NODE_NONE {
            return false;
        }
        self.modpfx(m, out);
        let ia = self.p().module_ast_const(tr.module);
        self.ident(tr.module, ia.at_const(ia.ext_name(tr.node)).as_data.name.text, out);
        let mut ord: u32 = 0;
        let x = self.p().idx();
        for i in x.mod_exts[m as usize]..x.mod_exts[m as usize + 1] {
            let e = x.exts[i as usize];
            if e == ext {
                break;
            }
            let ee = a.ext_extend(e);
            let ep = a.type_of(ee.target_type);
            let er = if ee.interface_type != NODE_NONE {
                a.resolution_def(ee.interface_type)
            } else {
                DefId { module: 0, node: NODE_NONE }
            };
            if er.module == tr.module && er.node == tr.node && ext_blanket(a, ep, a, m, e) >= 0 {
                ord += 1;
            }
        }
        if ord != 0 {
            out.push_str("__");
            out.push_str(format("{}", ord).as_str());
        }
        out.push_str("__");
        self.ident(m, a.at_const(a.ext_name(fnode)).as_data.name.text, out);
        return true;
    }

    pub(package) fn const_sym(self: &mut Self, m: ModuleId, cnode: NodeId, out: &mut String) bool {
        let a = self.p().module_ast_const(m);
        let own = a.at_const(cnode).kind == NodeKind::NODE_CONST && a.at_const(cnode).as_const_def().c_macro;
        let ext = a.at_const(cnode).kind == NodeKind::NODE_CONST && a.at_const(cnode).as_const_def().is_extern;
        let st = out.len();
        if !own && self.sym_override(m, cnode, out) {
            if ext {
                x_alias(self.p(), DefId { module: m, node: cnode }, out, st);
            }
            return true;
        }
        if ext {
            self.c_ident(m, a.at_const(a.at_const(cnode).as_data.const_def.name).as_data.name.text, out);
            x_alias(self.p(), DefId { module: m, node: cnode }, out, st);
            return true;
        }
        let tgt = self.method_target(m, cnode);
        if tgt.node == NODE_NONE {
            self.qualified(m, a.at_const(cnode).as_data.const_def.name, out);
            let cd = a.at_const(cnode).as_const_def();
            if cd.is_local || cd.c_macro {
                out.push_str("__l");
                if !gitems::stable_name(self.p(), m, cnode, out) {
                    out.push_u64(cnode);
                }
            }
            return true;
        }
        self.modpfx(m, out);
        let bb = self.p().builtin_of_decl(tgt.module, tgt.node);
        if bb >= 0 {
            out.push_str(bt_name(bb as BuiltinType));
        } else if !self.spec_inst_name(m, cnode, tgt, out) {
            let dn = self.p().module_ast_const(tgt.module).at_const(tgt.node);
            let nm = if dn.kind == NodeKind::NODE_TYPE_ALIAS {
                dn.as_data.type_alias.name
            } else {
                self.p().module_ast_const(tgt.module).ext_name(tgt.node)
            };
            self.ident(tgt.module, self.p().module_ast_const(tgt.module).at_const(nm).as_data.name.text, out);
        }
        out.push_str("__");
        self.ident(m, a.at_const(a.at_const(cnode).as_data.const_def.name).as_data.name.text, out);
        return true;
    }

    pub(package) fn method_by_name(self: &mut Self, rm: ModuleId, rt: TypeId, mname: str, out: &mut String) bool {
        let mut tg = DefId { module: 0, node: NODE_NONE };
        let md = self.find_method(rm, rt, mname, &mut tg);
        self.last_method_def = md;
        if md.node == NODE_NONE {
            return false;
        }
        let mut it = TyInstance {};
        if self.in_generic_extend(md.module, md.node) && self.p().module_ast_const(rm).targs_of(rt, &mut it) {
            if !self.inst_name(rm, &it, out) {
                return false;
            }
            self.mark_used(md.module);
            return self.inst_method(md, out);
        }
        return self.fn_sym(md.module, md.node, tg, out);
    }

    pub(package) fn inst_method(self: &mut Self, md: DefId, out: &mut String) bool {
        out.push_str("__");
        let a = self.p().module_ast_const(md.module);
        self.ident(md.module, a.at_const(a.ext_name(md.node)).as_data.name.text, out);
        let outer = self.pat_params;
        self.pat_params = true;
        let ok = self.iface_suffix(md.module, md.node, out);
        self.pat_params = outer;
        return ok;
    }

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
        let mid = self.ext_method(em, ext, mname);
        if mid == NODE_NONE {
            return false;
        }
        let md = DefId { module: em, node: mid };
        self.last_method_def = md;
        let mut it = TyInstance {};
        if ea.ext(ext).extend_def.generics.len != 0 && self.p().module_ast_const(rm).targs_of(rt, &mut it) {
            if !self.inst_name(rm, &it, out) {
                return false;
            }
            self.mark_used(md.module);
            return self.inst_method(md, out);
        }
        let tg = self.ext_target(em, ext);
        return self.fn_sym(md.module, md.node, tg, out);
    }

    pub(package) fn find_method(self: &mut Self, rm: ModuleId, rt: TypeId, mname: str, tg: &mut DefId) DefId {
        if self.rec_on {
            self.mlog.push(fnv(mname));
        }
        let none = DefId { module: 0, node: NODE_NONE };
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        let mut dm = y.module;
        let mut dd = NODE_NONE;
        let mut it = TyInstance { module: 0, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            dd = y.as_data.decl;
        } else if a.targs_of(rt, &mut it) {
            dm = it.module;
            dd = it.decl;
        }
        if dd == NODE_NONE && y.kind != TypeKind::TYPE_BUILTIN {
            return none;
        }
        let mut miss_key = if dd == NODE_NONE {
            1u64 << 63 | y.builtin() as u64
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
            let bt = DefId { module: self.p().core_module, node: self.p().builtin_decl(y.builtin()) };
            // Safety: `ext_tabs()` returns `self` or the frozen `prepare_shared` prototype outliving `self`.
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
        let mut skipped = false;
        let d = DefId { module: dm, node: dd };
        // Safety: `ext_tabs()` returns `self` or the frozen `prepare_shared` prototype outliving `self`.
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

    fn ext_tabs(self: &mut Self) *const Mangler {
        if self.base != null {
            return self.base;
        }
        self.ext_build();
        return self;
    }

    fn ext_first(t: &Mangler, d: DefId) u32 {
        return switch t.ext_head.get(&skey_mix(0, d.module as u64 << 32 | d.node as u64)) {
            Some(v) => *v,
            None => EXT_END,
        };
    }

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

    fn ext_method(self: &Self, em: ModuleId, ext: NodeId, mname: str) NodeId {
        let da = self.p().module_ast_const(em);
        let src = self.p().modules.at(em as usize).source.as_str();
        let ms = da.ext(ext).extend_def.items;
        for j in 0..ms.len {
            let mid = da.list(ms)[j as usize];
            let mn = da.at_const(mid);
            if mn.kind != NodeKind::NODE_FUNCTION {
                continue;
            }
            let sp = da.at_const(da.ext_name(mid)).as_data.name.text;
            if src.slice(sp.start as usize, sp.end as usize) == mname {
                return mid;
            }
        }
        return NODE_NONE;
    }

    pub(package) fn conform_ext(self: &mut Self, rm: ModuleId, rt: TypeId, iface: DefId, em: &mut ModuleId) NodeId {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut it = TyInstance { module: y.module, decl: NODE_NONE, n: 0 };
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            it.decl = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_BUILTIN {
            it.module = self.p().core_module;
            it.decl = self.p().builtin_decl(y.builtin());
        } else if !self.p().module_ast_const(rm).targs_of(rt, &mut it) {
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
        // Safety: `ext_tabs()` returns `self` or the frozen `prepare_shared` prototype outliving `self`.
        let et = unsafe &*self.ext_tabs();
        let mut r = Mangler::ext_first(et, DefId { module: it.module, node: it.decl });
        let mut any_iface = false;
        while r != EXT_END {
            let row = *et.ext_rows.at(r as usize);
            r = *et.ext_next.at(r as usize);
            let xm = (row >> 32) as ModuleId;
            let iid = row as NodeId;
            let da = self.p().module_ast_const(xm);
            let ed = da.ext_extend(iid);
            if ed.interface_type == NODE_NONE {
                continue;
            }
            let ir = da.resolution_def(ed.interface_type);
            if ir.module != iface.module || ir.node != iface.node {
                continue;
            }
            any_iface = true;
            let pat = da.type_of(ed.target_type);
            let identity = ext_is_identity(da, pat, da, xm, iid);
            if !identity && (it.n == 0 || !self.ext_applies_inst(xm, iid, rm, &it)) {
                continue;
            }
            let mut bounded = false;
            for g in 0..ed.generics.len {
                bounded = bounded || da.ext(da.list(ed.generics)[g as usize]).generic_param.bounds.len != 0;
            }
            if bounded {
                let mut lp: [DefId; 8] = [[0] = DefId { module: 0, node: NODE_NONE }];
                let mut la: [TypeId; 8] = [[0] = TYPE_NONE];
                let mut ln: u32 = 0;
                if it.n != 0 && ed.generics.len <= 8 && self.p().ext_solve(xm, iid, rm, &it, &mut lp, &mut la, &mut ln) && !self.p().ext_bounds_concrete(
                    xm,
                    iid,
                    &lp,
                    &la,
                    ln,
                    rm,
                    0,
                ) {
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

    pub(package) fn ext_applies_inst(self: &mut Self, em: ModuleId, ext: NodeId, rm: ModuleId, it: &TyInstance) bool {
        let ea = self.p().module_ast_const(em);
        let pat = ea.type_of(ea.ext(ext).extend_def.target_type);
        if ext_is_identity(ea, pat, ea, em, ext) {
            return true;
        }
        let mut pi = TyInstance {};
        let _ = ea.targs_of(pat, &mut pi);
        let gens = ea.ext(ext).extend_def.generics;
        let np = ext_arity(ea, ext, pi.n);
        if np > it.n {
            return false;
        }
        for j in 0..np {
            let pj = pi.args[j as usize];
            let x = xarg_of(ea, pj, ea, em, gens);
            if x.kind == XA_FIXED {
                let mut g = TYPE_NONE;
                if !self.ground(rm, it.args[j as usize], rm, &mut g) || g != pj {
                    return false;
                }
            } else if x.kind == XA_FORM {
                let mut v: i64 = 0;
                let mut vbt = BuiltinType::BT_COUNT;
                let mut q = i128::zero();
                let bt = self.p().const_param_bt(em, ea.list(gens)[x.par as usize]);
                if !self.fold_cval_at(rm, it.args[j as usize], &mut v, &mut vbt, self.subs.len()) || !xarg_solve(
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

    pub(package) fn free_method(self: &mut Self, dm: ModuleId, dd: NodeId, ext: &mut NodeId) NodeId {
        let key = skey_mix(0, dm as u64 << 32 | dd as u64);
        switch self.free_memo.get(&key) {
            Some(v) => {
                *ext = (*v >> 32) as NodeId;
                return (*v & 0xFFFFFFFFu64) as NodeId;
            },
            None => {},
        }
        *ext = NODE_NONE;
        let mut mid = NODE_NONE;
        let _ = self.scan_extend_methods(dm, dm, dd, "free", true, ext, &mut mid);
        self.free_memo.insert(key, (*ext) as u64 << 32 | mid as u64);
        return mid;
    }

    pub(package) fn free_target(self: &mut Self, rm: ModuleId, rt: TypeId, user: bool, out: &mut String) bool {
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
        if y.kind == TypeKind::TYPE_FUNCTION {
            let is_clos = switch self.p().module_ast_const(y.module).closure_fact_ref(y.as_data.decl) {
                Some(cf) => cf.is_closure,
                None => false,
            };
            if !is_clos {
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
            let it = *a.instance(y.as_data.inst);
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
                let it2 = *a.instance(y.as_data.inst);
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

    pub(package) fn enum_tag(self: &mut Self, m: ModuleId, decl: NodeId, variant: NodeId, out: &mut String) {
        let a = self.p().module_ast_const(m);
        let src = self.p().modules.at(m as usize).source.as_str();
        let vs = a.at_const(a.at_const(variant).as_data.variant.name).as_data.name.text;
        if a.ext_agg(decl).is_extern {
            let st = out.len();
            out.push_str(src.slice(vs.start as usize, vs.end as usize));
            x_alias(self.p(), DefId { module: m, node: decl }, out, st);
            return;
        }
        if self.tn_on && a.ext(decl).aggregate.generics.len == 0 {
            let h = self.decl_key(m, decl);
            if h != 0 {
                self.need_name(h, true);
            }
        }
        let start = out.len();
        self.modpfx(m, out);
        let es = a.at_const(a.ext_name(decl)).as_data.name.text;
        let en = src.slice(es.start as usize, es.end as usize);
        out.push_str(en);
        if self.shadows(m) && escaped_stem(en, |w: str| self.shadowed(w)) {
            out.push_str("_");
        }
        out.push_str("_");
        out.push_str(src.slice(vs.start as usize, vs.end as usize));
        if escaped_stem(out.as_str().slice(start, out.len()), c_std_macro) {
            out.push_str("_");
        }
        self.lib_escape(out, start);
    }

    pub(package) fn niche(self: &Self, m: ModuleId, decl: NodeId, some: &mut NodeId, none: &mut NodeId) lay::Niche {
        let a = self.p().module_ast_const(m);
        if !a.niche_shape(decl, some, none) {
            return lay::NO_NICHE;
        }
        let pty = a.member_ty(a.list(a.at_const(*some).as_data.variant.payload)[0]);
        let mut rm = m;
        let mut rt = TYPE_NONE;
        if pty == TYPE_NONE || !self.resolve(m, pty, &mut rm, &mut rt) {
            return lay::NO_NICHE;
        }
        let ra = self.p().module_ast_const(rm);
        let k = lay::niche_kind_of(self.p(), ra, self.nd, rt);
        if k == lay::NK_BOX {
            let it = *ra.instance(ra.type_at(rt).as_data.inst);
            let mut vm = rm;
            let mut vt = TYPE_NONE;
            if !self.resolve(rm, it.args[0], &mut vm, &mut vt) || self.p().module_ast_const(vm).type_at(vt).kind == TypeKind::TYPE_DYN {
                return lay::NO_NICHE;
            }
        }
        return self.niche_sub(rm, ra, k, rt);
    }

    pub(package) fn niche_ty(
        self: &Self,
        rm: ModuleId,
        rt: TypeId,
        dm: &mut ModuleId,
        dn: &mut NodeId,
        some: &mut NodeId,
        none: &mut NodeId,
    ) lay::Niche {
        let y = *self.p().module_ast_const(rm).type_at(rt);
        let mut it = TyInstance { n: 0 };
        if y.kind == TypeKind::TYPE_ENUM {
            *dm = y.module;
            *dn = y.as_data.decl;
        } else if y.kind == TypeKind::TYPE_INSTANCE {
            it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
            *dm = it.module;
            *dn = it.decl;
        } else {
            return lay::NO_NICHE;
        }
        let a = self.p().module_ast_const(*dm);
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
            a.member_ty(a.list(a.at_const(*some).as_data.variant.payload)[0]),
            &mut pm,
            &mut pt,
        ) {
            return lay::NO_NICHE;
        }
        let pa = self.p().module_ast_const(pm);
        let k = lay::niche_kind_of(self.p(), pa, self.nd, pt);
        if k == lay::NK_BOX {
            let bi = *pa.instance(pa.type_at(pt).as_data.inst);
            let mut vm: ModuleId = 0;
            let mut vt = TYPE_NONE;
            let ok = if pm == *dm {
                self.inst_arg(*dm, *dn, &it, rm, bi.args[0], &mut vm, &mut vt)
            } else {
                self.resolve(pm, bi.args[0], &mut vm, &mut vt)
            };
            if !ok || self.p().module_ast_const(vm).type_at(vt).kind == TypeKind::TYPE_DYN {
                return lay::NO_NICHE;
            }
        }
        return self.niche_sub(pm, pa, k, pt);
    }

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
        let a = self.p().module_ast_const(dm);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_GENERIC && y.module == dm {
            let gens = a.ext(dn).aggregate.generics;
            for i in 0..gens.len {
                if i as u8 >= it.n {
                    break;
                }
                if a.list(gens)[i as usize] == y.as_data.decl {
                    return self.resolve(am, it.args[i as usize], rm, rt);
                }
            }
        }
        return self.resolve(dm, t, rm, rt);
    }

    pub(package) fn holds_secret(self: &mut Self, m: ModuleId, t: TypeId) bool {
        if self.secret.node == NODE_NONE {
            return false;
        }
        let mut seen = Set::<u64>::new();
        return self.reaches_kind(m, t, &mut seen, 0, 1);
    }

    pub(package) fn takes_secret(self: &mut Self, m: ModuleId, node: NodeId) bool {
        if self.secret.node == NODE_NONE {
            return false;
        }
        let a = self.p().module_ast_const(m);
        let ps = a.ext(node).function.params;
        for i in 0..ps.len {
            let t = a.type_of(a.at_const(a.list(ps)[i as usize]).as_data.parameter.ty);
            if t != TYPE_NONE && self.holds_secret(m, t) {
                return true;
            }
        }
        return false;
    }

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
            let r = self.reaches_kind(m, t, &mut seen, 0, 0);
            self.dyn_seen = seen;
            self.dyn_memo.insert(key, r);
            return r;
        }
        let mut seen = replace(&mut self.dyn_seen, Set::<u64>::new());
        seen.clear();
        let r = self.reaches_kind(m, t, &mut seen, 0, 0);
        self.dyn_seen = seen;
        return r;
    }

    pub(package) fn sig_reaches_dyn(self: &mut Self, m: ModuleId, node: NodeId) bool {
        let a = self.p().module_ast_const(m);
        let mut ps = NodeList { start: 0, len: 0 };
        let mut rs = NodeList { start: 0, len: 0 };
        let _ = a.sig_lists(node, &mut ps, &mut rs);
        for k in 0..2u32 {
            let l = ast::pick(k == 0, ps, rs);
            for i in 0..l.len {
                let id = a.list(l)[i as usize];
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

    fn reaches_kind(self: &mut Self, m: ModuleId, t: TypeId, seen: &mut Set<u64>, depth: u32, mode: u8) bool {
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
        let ra = self.p().module_ast_const(rm);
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
            let cf = fa.closure_fact_ref(y.as_data.decl);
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
            if !hit && !y.fn_sig() {
                switch cf {
                    Some(c) => {
                        let caps = fa.caps_slice(c);
                        for i in 0..c.ncaps {
                            if self.reaches_kind(sm, caps[i as usize].ty, seen, depth + 1, mode) {
                                hit = true;
                                break;
                            }
                        }
                    },
                    None => {},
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
        if mode != 2 {
            let key = rm as u64 << 32 | rt as u64;
            if seen.contains(&key) {
                return false;
            }
            seen.insert(key);
        }
        let da = self.p().module_ast_const(dm);
        let n = da.at_const(dn);
        if n.kind != NodeKind::NODE_STRUCT && n.kind != NodeKind::NODE_ENUM || mode == 2 && n.kind == NodeKind::NODE_STRUCT && da.ext_agg(
            dn,
        ).is_union {
            return false;
        }
        let mut nb: usize = 0;
        if it.n != 0 {
            nb = self.push_generics(dm, da.ext(dn).aggregate.generics, rm, &it);
        }
        let is_tuple = da.ext_agg(dn).is_tuple;
        let ms = da.ext(dn).aggregate.members;
        let mut hit = false;
        for i in 0..ms.len {
            let mid = da.list(ms)[i as usize];
            let mk = da.at_const(mid).kind;
            if n.kind == NodeKind::NODE_STRUCT && (mk == NodeKind::NODE_FIELD || is_tuple) {
                if self.reaches_kind(dm, da.member_ty(mid), seen, depth + 1, mode) {
                    hit = true;
                    break;
                }
            } else if n.kind == NodeKind::NODE_ENUM && mk == NodeKind::NODE_VARIANT {
                let pl = da.at_const(mid).as_data.variant.payload;
                for j in 0..pl.len {
                    if self.reaches_kind(dm, da.member_ty(da.list(pl)[j as usize]), seen, depth + 1, mode) {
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

    pub(package) fn holds_box(self: &mut Self, m: ModuleId, t: TypeId, depth: u32) bool {
        let mut unused = Set::<u64>::new();
        return self.reaches_kind(m, t, &mut unused, depth, 2);
    }

    pub(package) fn niche_path(self: &mut Self, m: ModuleId, some: NodeId, k: lay::Niche, sep: str, out: &mut String) {
        let kind = k.kind;
        let a = self.p().module_ast_const(m);
        let vd = a.at_const(some).as_variant();
        out.push_str(sep);
        out.push_str("payload.");
        if kind == lay::NK_BOOL {
            out.push_str("__sc_niche");
            return;
        }
        self.ident(m, a.at_const(vd.name).as_data.name.text, out);
        let pid = a.list(vd.payload)[0];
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
            let (mut im, mut idn, mut is, mut inn) = (k.pm, NODE_NONE, NODE_NONE, NODE_NONE);
            let inner = self.niche_ty(k.pm, k.pt, &mut im, &mut idn, &mut is, &mut inn);
            self.niche_path(im, is, inner, ".", out);
            return;
        }
        if kind == lay::NK_VIEW {
            let sa = self.p().module_ast_const(self.nd.strd.mid);
            let ms = sa.ext(self.nd.strd.node).aggregate.members;
            let mut n: u32 = 0;
            for i in 0..ms.len {
                let fid = sa.list(ms)[i as usize];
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
        let ba = self.p().module_ast_const(self.ph_box.mid);
        let ms = ba.ext(self.ph_box.node).aggregate.members;
        for i in 0..ms.len {
            let fid = ba.list(ms)[i as usize];
            if ba.at_const(fid).kind == NodeKind::NODE_FIELD {
                out.push_str(".");
                self.field_ident(self.ph_box.mid, fid, out);
                return;
            }
        }
    }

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

    fn join_decl(self: &mut Self, base: str, decl: str, out: &mut String) {
        out.push_str(base);
        if decl.len() != 0 && decl.byte_at(0) != b'[' {
            out.push_str(" ");
        }
        out.push_str(decl);
    }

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

    /// Spell the C11 declarator of concrete type `(pm, t)` around `decl` into `out`.
    /// Return false on unsupported forms; `out` may contain partial text that callers must discard.
    pub(package) fn ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        self.type_depth += 1;
        let r = self.ctype_i(pm, t, decl, out);
        self.type_depth -= 1;
        return r;
    }

    pub(package) fn param_ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let mut rm = pm;
        let mut rt = t;
        let res = self.resolve(pm, t, &mut rm, &mut rt);
        if self.c128_decl(ast::pick(res, rm, pm), ast::pick(res, rt, t), decl, out) {
            return true;
        }
        if res && self.p().module_ast_const(rm).type_at(rt).kind == TypeKind::TYPE_ARRAY {
            self.arr_const = true;
        }
        let ok = self.ctype(pm, t, decl, out);
        self.arr_const = false;
        return ok;
    }

    pub(package) fn ret_ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let mut rm = pm;
        let mut rt = t;
        let res = self.resolve(pm, t, &mut rm, &mut rt);
        return self.c128_decl(ast::pick(res, rm, pm), ast::pick(res, rt, t), decl, out) || self.ctype(pm, t, decl, out);
    }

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

    // Emit the C11 type declarator for `(pm, t)` wrapping optional identifier `decl` into `out`.
    // Handles C declarator precedence for pointers/arrays/function pointers, extern C tag overrides,
    // slice/dyn/tuple structs, and queues any newly referenced aggregate/array wrappers for definition.
    fn ctype_i(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let a = self.p().module_ast_const(pm);
        let y = *a.type_at(t);
        if y.kind == TypeKind::TYPE_BUILTIN {
            self.join_decl(bt_c_decl(y.builtin()), decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_STRUCT || y.kind == TypeKind::TYPE_ENUM {
            if self.p().module_ast_const(y.module).ext_agg(y.as_data.decl).is_extern {
                let st = out.len();
                if !self.sym_override(y.module, y.as_data.decl, out) {
                    if y.kind == TypeKind::TYPE_ENUM {
                        out.push_str("enum ");
                    } else {
                        out.push_str(
                            if_s(
                                self.p().module_ast_const(y.module).ext_agg(y.as_data.decl).is_union,
                                "union ",
                                "struct ",
                            ),
                        );
                    }
                    self.c_ident(
                        y.module,
                        self.p().module_ast_const(y.module).at_const(
                            self.p().module_ast_const(y.module).ext_name(y.as_data.decl),
                        ).as_data.name.text,
                        out,
                    );
                }
                x_alias(self.p(), DefId { module: y.module, node: y.as_data.decl }, out, st);
            } else {
                let st = out.len();
                self.qualified(y.module, self.p().module_ast_const(y.module).ext_name(y.as_data.decl), out);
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
                if qual {
                    inner.push_str("const ");
                }
                inner.push_str(decl);
                inner.push_str("[");
                inner.push_u64(n as u64);
                inner.push_str("]");
                return self.arr_elem_ctype(pm, y.as_data.elem, &inner, out);
            }
            inner.push_str("*");
            inner.push_str(decl);
            self.ptr_depth += 1;
            let ok = self.ctype(pm, y.as_data.elem, &inner, out);
            self.ptr_depth -= 1;
            return ok;
        }
        if y.kind == TypeKind::TYPE_MASK {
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
            let it = *a.instance(y.as_data.inst);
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
            let st = out.len();
            if !self.sym_override(y.module, y.as_data.decl, out) {
                let dn = self.p().module_ast_const(y.module).at_const(y.as_data.decl);
                self.c_ident(
                    y.module,
                    self.p().module_ast_const(y.module).at_const(dn.as_data.type_alias.name).as_data.name.text,
                    out,
                );
            }
            x_alias(self.p(), DefId { module: y.module, node: y.as_data.decl }, out, st);
            self.join_decl("", decl, out);
            return true;
        }
        if y.kind == TypeKind::TYPE_FUNCTION {
            let has_caps = switch self.p().module_ast_const(y.module).closure_fact_ref(y.as_data.decl) {
                Some(cf) => cf.ncaps != 0,
                None => false,
            };
            if has_caps {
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
            self.ptr_depth += 1;
            let ok = self.fn_ptr_ctype(pm, &y, decl, out);
            self.ptr_depth -= 1;
            return ok;
        }
        return self.ctype_rest(pm, t, &y, decl, out);
    }

    fn arr_elem_ctype(self: &mut Self, pm: ModuleId, t: TypeId, decl: str, out: &mut String) bool {
        let pd = replace(&mut self.ptr_depth, 0);
        let ok = self.ctype(pm, t, decl, out);
        self.ptr_depth = pd;
        return ok;
    }

    fn ctype_ptr(self: &mut Self, pm: ModuleId, y: &Ty, decl: str, out: &mut String) bool {
        let mut elm = pm;
        let mut elt = y.as_data.elem;
        if !self.resolve(pm, y.as_data.elem, &mut elm, &mut elt) {
            elm = pm;
            elt = y.as_data.elem;
        }
        let el = *self.p().module_ast_const(elm).type_at(elt);
        let mut cp = y.qualifier == TypeQualifier::TYPE_QUAL_CONST as u8;
        if y.kind == TypeKind::TYPE_REFERENCE {
            cp = y.qualifier != TypeQualifier::TYPE_QUAL_MUT as u8;
        }
        if el.kind == TypeKind::TYPE_ARRAY && self.is_zst(elm, elt) {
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
            el_ptr = (switch self.p().module_ast_const(el.module).closure_fact_ref(el.as_data.decl) {
                Some(cf) => cf.ncaps == 0,
                None => true,
            });
        }
        if cp && el_ptr {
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

    pub(package) fn ptr_wraps(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        if y.kind != TypeKind::TYPE_ARRAY || self.arr_len(rm, &y) <= 0 {
            return false;
        }
        let h0 = self.hide_from(env, rm, rt);
        let r = !self.is_zst(rm, y.as_data.arr.elem) && self.agg_elem(rm, y.as_data.arr.elem);
        self.unhide(h0);
        return r;
    }

    fn wrap_name(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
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
                let mut cn = format("__sc_v{}", n / k);
                cn.push_str(nm.slice(6 + nm.slice(6, nm.len()).find("_") as usize, nm.len()));
                if !self.vec_def(pm, elem, &cn, n / k, 16, 16) {
                    return false;
                }
                el = format("union {{\n    {};\n    {} c[{}];\n  }}", el.as_str(), cn.as_str(), k);
            }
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

    pub(package) fn lane_check_use(self: &mut Self) {
        let nm = "__sc_lane_check";
        let h = fnv(nm);
        if !self.pack_seen.contains(&h) {
            self.pack_seen.insert(h);
            self.pack_reqs.push(WrapReq { h: h, elem: String::from_str(nm), body: String::from_str(LANE_CHECK_C) });
        }
        self.pack_use(h);
    }

    pub(package) const fn vec_chunked(self: &Self, size: u64, align: u64) bool {
        return self.vec_regs && size > self.vec_reg_bytes && size % 16 == 0 && align == 16;
    }

    fn pack_use(self: &mut Self, h: u64) {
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

    pub(package) fn arr_result(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        if t == TYPE_NONE || !self.resolve(pm, t, &mut rm, &mut rt) {
            return false;
        }
        let y = *self.p().module_ast_const(rm).type_at(rt);
        return y.kind == TypeKind::TYPE_ARRAY && self.arr_len(rm, &y) > 0;
    }

    pub(package) fn fn_ret_pack(self: &mut Self, pm: ModuleId, t: TypeId, out: &mut String) bool {
        let mut rm = pm;
        let mut rt = t;
        for _ in 0..8 {
            if !self.resolve(rm, rt, &mut rm, &mut rt) {
                return false;
            }
            let y = *self.p().module_ast_const(rm).type_at(rt);
            if y.kind == TypeKind::TYPE_REFERENCE || y.kind == TypeKind::TYPE_POINTER {
                rt = y.as_data.elem;
                continue;
            }
            if y.kind == TypeKind::TYPE_DYN {
                let it = *self.p().module_ast_const(rm).instance(y.as_data.inst);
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
            let cf = fa.closure_fact_ref(y.as_data.decl);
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

    pub(package) fn pack_take(self: &mut Self, rq: WrapReq) {
        if !self.pack_seen.contains(&rq.h) {
            self.pack_seen.insert(rq.h);
            self.pack_reqs.push(rq);
        }
    }

    pub(package) fn wrap_take(self: &mut Self, rq: WrapReq) {
        if !self.wrap_seen.contains(&rq.h) {
            self.wrap_seen.insert(rq.h);
            self.wrap_reqs.push(rq);
        }
    }

    fn agg_elem(self: &mut Self, pm: ModuleId, t: TypeId) bool {
        let mut rm = pm;
        let mut rt = t;
        let mut env: usize = 0;
        if !self.resolve_env(pm, t, &mut rm, &mut rt, &mut env) {
            return false;
        }
        let a = self.p().module_ast_const(rm);
        let y = *a.type_at(rt);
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
        if da.ext_agg(y.as_data.decl).is_extern {
            return false;
        }
        return y.kind == TypeKind::TYPE_STRUCT || da.enum_has_payload(y.as_data.decl);
    }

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
        self.join_decl("void", decl, out);
        return true;
    }

    pub(package) fn inst_name(self: &mut Self, pm: ModuleId, it: &TyInstance, out: &mut String) bool {
        self.seg_depth += 1;
        let r = self.inst_name_i(pm, it, out);
        self.seg_depth -= 1;
        return r;
    }

    pub(package) fn inst_type_name(self: &mut Self, pm: ModuleId, it: &TyInstance, out: &mut String) bool {
        self.type_depth += 1;
        let r = self.inst_name(pm, it, out);
        self.type_depth -= 1;
        return r;
    }

    fn inst_name_i(self: &mut Self, pm: ModuleId, it: &TyInstance, out: &mut String) bool {
        if self.p().has_gen_syntax {
            let da = self.p().module_ast_const(it.module);
            if da.at_const(it.decl).kind == NodeKind::NODE_STRUCT && da.ext_agg(it.decl).is_generative {
                let mut ga: [TypeId; 8] = [TYPE_NONE; 8];
                let mut all_ok = true;
                for k in 0..it.n {
                    let mut g = TYPE_NONE;
                    if !self.ground_l(pm, it.args[k as usize], pm, self.subs.len(), &mut g, 0) {
                        all_ok = false;
                        break;
                    }
                    ga[k as usize] = g;
                }
                if all_ok {
                    // Safety: `module_ast_ptr(pm)` is valid for serial generative-type resolution.
                    let par = unsafe &mut *self.p().module_ast_ptr(pm);
                    let raw = par.intern_instance(it.module, it.decl, ga[0..it.n as usize]);
                    let gm = self.p().gen_ty_of(raw);
                    if gm != TYPE_NONE {
                        let gy = *par.type_at(gm);
                        let gnm = self.p().module_ast_const(gy.module).ext_name(gy.as_data.decl);
                        self.qualified(gy.module, gnm, out);
                        return true;
                    }
                }
            }
        }
        let base9 = out.len();
        let nm = self.p().module_ast_const(it.module).ext_name(it.decl);
        self.qualified(it.module, nm, out);
        let mut ne = it.n;
        while ne > 0 {
            let mut gm = pm;
            let mut gt = it.args[(ne - 1) as usize];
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
        if self.agg_on && self.p().tt.deref().get_ref().vec_of(it.module, it.decl, it.args[0..it.n as usize]).kind == TypeKind::TYPE_ERROR {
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
                    ev.xs.push(it.args[k9 as usize]);
                }
                ev.subs = subs_copy(&self.subs);
                self.rec.push(ev);
            }
        }
        return true;
    }

    pub(package) fn rec_dup_once(self: &mut Self, k: u64) bool {
        let mixed = k.wrapping_mul(1099511628211u64) ^ self.mark_ctx as u64;
        if self.rec_dups.contains(&mixed) {
            return false;
        }
        self.rec_dups.insert(mixed);
        return true;
    }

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
            it.args[k as usize] = ev.xs[k as usize];
        }
        let sn = subs_copy(&ev.subs);
        self.agg_reqs.push(AggReq { pm: ev.a as ModuleId, it: it, subs: sn });
    }
}

const fn sig_len(fa: &Ast, y: &Ty, cf: Option<&ClosureFact>, ret: bool) u32 {
    if y.fn_sig() {
        return fa.sig_len(y, ret);
    }
    switch cf {
        Some(c) => {
            return pick(ret, c.nrets, c.nparams);
        },
        None => {},
    }
    return sig_list(fa, y, ret).len;
}

const fn sig_list(fa: &Ast, y: &Ty, ret: bool) NodeList {
    let mut ps = NodeList { start: 0, len: 0 };
    let mut rs = NodeList { start: 0, len: 0 };
    let _ = fa.sig_lists(y.as_data.decl, &mut ps, &mut rs);
    return pick(ret, rs, ps);
}

fn sig_ty(fa: &Ast, y: &Ty, cf: Option<&ClosureFact>, ret: bool, i: u32) TypeId {
    if y.fn_sig() {
        return fa.sig_at(y, ret, i);
    }
    switch cf {
        Some(c) => {
            let k = if ret {
                c.ncaps + c.nparams + i
            } else {
                c.ncaps + i
            };
            return fa.caps_slice(c)[k as usize].ty;
        },
        None => {},
    }
    let id = fa.list(sig_list(fa, y, ret))[i as usize];
    let n = fa.at_const(id);
    if n.kind == NodeKind::NODE_PARAMETER && (ret || n.as_data.parameter.ty != NODE_NONE) {
        return fa.type_of(n.as_data.parameter.ty);
    }
    return fa.type_of(id);
}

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

pub(package) fn conf_key(p: &loader::Package, iface: DefId) u64 {
    let a = p.module_ast_const(iface.module);
    let n = a.at_const(a.ext_name(iface.node)).as_data.name.text;
    return fnv(p.modules.at(iface.module as usize).source.as_str().slice(n.start as usize, n.end as usize)) ^ CONF_SALT;
}

const CONF_SALT: u64 = 0x636F6E666F726D73;

pub(package) const fn if_s(c: bool, a: str<'static>, b: str<'static>) str<'static> {
    if c {
        return a;
    }
    return b;
}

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

fn push_cval(out: &mut String, v: i64, bt: BuiltinType) {
    if v < 0 && !bt_is_unsigned(bt) {
        out.push_str("n");
        out.push_u64((v as u64).wrapping_neg());
    } else {
        out.push_u64(v as u64);
    }
}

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

fn secret_decl(p: &loader::Package) loader::LookupHit {
    let m = p.find("std::crypto::secret");
    if m < 0 {
        return loader::LookupHit { node: NODE_NONE, mid: 0 };
    }
    return loader::LookupHit { node: p.lookup(loader::FROM_ANY, m as ModuleId, "Secret", true), mid: m as ModuleId };
}
