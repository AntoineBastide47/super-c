// Single source of target facts: ISAs, calling conventions, object formats, OSes, and debug formats.
// Shared passes query a `TARGETS` row or part table, never target names or raw indices.
// `OSES` and `ISAS` indices are append-only: they define `@platform`/`@arch` mask bits and `std::target` discriminants.
import ir::cpu_features as cf;

/// Static ISA capability table queried by LIR, vectorization, and codegen; indices in `ISAS` are ABI-stable.
pub(package) struct Isa {
    pub(package) name: str<'static>,
    pub(package) variant: str<'static>,
    pub(package) ptr_bytes: u8,
    pub(package) fn_features: bool, /// allows per-function `@target_feature` (false on wasm32: whole-module validation)
    pub(package) levels: bool, /// dispatches across x86-64 psABI levels
    pub(package) ext_flags: bool, /// C feature flags append to `-march`/`-mcpu` (e.g. `+dotprod`)
    pub(package) naked: bool,
    pub(package) return_address: bool,
    pub(package) mask_fold: bool, /// sums lane masks faster than extracting lane bits (e.g. Neon)
    pub(package) scalar_fma: bool, /// baseline scalar FMA without extra feature flag
    pub(package) merge_apart: bool, /// C backend may merge unaliased-unproven vector loads/stores in one loop
    pub(package) vector_bytes: u8, /// native vector register width in bytes; 0 disables LIR vectorization
    /// Register vector conversion/shift tier (`lir::ir::Package::vops`): 0 memory, 1 partial, 2 full.
    pub(package) vector_ops: u8,
    pub(package) vector_mulh: u8, /// lane-byte-size bitmask (1, 2, 4) for register high-multiply
    pub(package) vector_float: bool, /// register abs, FMA (with feature), and C fmin/fmax on float vectors
    pub(package) vector_round: bool, /// baseline register floor/ceil/trunc on float vectors
    pub(package) vector_round_away: bool, /// single-instruction round-halfway-away-from-zero (FRINTA)
    pub(package) popcount: bool, /// baseline single-instruction scalar popcount
    pub(package) ret_regs: u32, /// max aggregate return size in registers across all CCs on this ISA (0 = none)
    pub(package) mul_high: bool, /// single-instruction 64-bit high multiply
    pub(package) bswap: bool,
    pub(package) bitrev: bool,
    pub(package) vector_ucmp: bool, /// native unsigned integer vector comparisons
    pub(package) ccmp: bool, /// chained conditional compare (ARM64 CCMP)
    pub(package) post_index: bool, /// post-indexed addressing updates base register in one instruction
    pub(package) store_pair: bool, /// adjacent-register pair store (ARM64 STP)
    pub(package) fill_inline: bool, /// native backend inlines small fills up to `MEM_INLINE`
    pub(package) wide_counters: bool, /// carry 32-bit loop index counters sign/zero-extended to 64 bits
    pub(package) arg_copy: u32, /// max aggregate size passed by backend copy (`0xFFFFFFFF` = all; 0 = none)
    pub(package) vector_copies: u32, /// default vector loop interleave factor on non-Apple cores
    pub(package) tight_regs: bool, /// small allocatable register file (16 GP / 16 XMM): tighter inline/loop budgets
    pub(package) vector_accs: u8, /// vector reduction accumulator register budget (0 = no vectors)
    pub(package) vector_homes: u8, /// cross-block vector home budget in call-free bodies (0 = unbounded)
    pub(package) vector_homes_calls: u8, /// cross-block vector home budget in call-bearing bodies
    pub(package) vector_temps: u8, /// intra-block vector scratch register budget
    pub(package) vector_sat: u8, /// lane-byte-size bitmask (1, 2, 4) for register saturating add/sub
    pub(package) vector_absd: u8, /// lane-byte-size bitmask for register absolute difference
    /// Lane-byte-size bitmasks for register vector bit ops: bits 0..7 `clz`, 8..15 `popcnt`, 16..23 `bswap`.
    pub(package) vector_bits: u32,
    pub(package) mask_bits: bool, /// single-instruction 16-byte lane mask extraction (PMOVMSKB)
    pub(package) cmp_bits: bool, /// lane comparison bitmask extraction cheaper than mask-AND + sum
    pub(package) lane_insert: bool, /// scalar insertion into any vector lane in registers
    pub(package) lane_mem: bool, /// single-instruction single-lane load/store
    /// Float vector IEEE minimumNumber/maximumNumber lowering (`VMIN_*`): 0 scalar, 1 exact, 2 quiet, 3 num.
    pub(package) vminnum: u8,
    pub(package) vector_perm3: u8, /// instruction cost to permute lanes across up to 3 vectors (0 = unsupported)
    pub(package) vector_ld3: u8, /// instruction cost for group-of-3 deinterleaving load (0 = use `vector_perm3`)
    /// Space-separated lowercase mnemonics documented as data-independent-timing (VEX adds `v` prefix).
    pub(package) const_time: str<'static>,
    pub(package) bit_ct: bool, /// `O_CLZ`/`O_CTZ` lower to branchless constant-time instructions
    pub(package) vector_sumw: u16, /// widening lane-sum bitmask (`lir::loops::sumw_bit`)
    pub(package) vector_mulw: u16, /// widening lane-product bitmask: unsigned bits 0..7, signed bits 8..15
    pub(package) vector_dot: u16, /// dot-product lane-size bitmask: unsigned bits 0..7, signed bits 8..15
    pub(package) access_pairs: bool, /// single-instruction adjacent load/store pairs (LDP/STP)
    pub(package) sum_trees: bool, /// reassociate sum chains into parallel trees
    pub(package) vector_reduce: u8, /// extra instructions per halving reduction step beyond scalar add
    pub(package) pairs: bool, /// split i128 into 64-bit word pairs
    pub(package) half_cvt: bool, /// baseline binary16 <-> f32 conversion
    pub(package) switch_tree: bool, /// lower sparse/range switches to compare trees
    pub(package) switch_tables: bool, /// supports value lookup tables and argument-passing jump tables
    pub(package) simd_backend: str<'static>,
    /// Space-separated C headers whose functions expand via `target::intrin` templates (no object definition).
    pub(package) intrinsics: str<'static>,
}

/// Calling convention parameters overriding ISA defaults for varargs, HFA passing, and aggregate returns.
pub(package) struct CallConv {
    pub(package) name: str<'static>,
    pub(package) va_list_bytes: u8,
    pub(package) vector_copies: u8, /// override for `Isa.vector_copies` (0 = inherit)
    pub(package) hfa_regs: bool, /// pass homogeneous float aggregates one element per register
    pub(package) arg_copy: u32, /// override for `Isa.arg_copy` (0 = inherit)
    pub(package) c_ret_regs: u32, /// max C ABI aggregate return size in registers (0 = inherit `Isa.ret_regs`)
}

/// Object-file format capabilities controlling section syntax, symbol visibility, PIC, and export lists.
pub(package) struct ObjFormat {
    pub(package) name: str<'static>,
    pub(package) sections: u8, /// `@unsafe(link_section)` syntax rule (`SEC_*`)
    pub(package) hidden: bool,
    pub(package) pic: bool,
    pub(package) soname: str<'static>, /// linker flag prefix for shared-library install name; empty if none
    pub(package) export_list: u8, /// export-list format (`EXP_*`)
}

/// Operating-system metadata for SDK discovery, runtime packaging, C dialect flags, and shared-library naming.
pub(package) struct Os {
    pub(package) name: str<'static>,
    pub(package) variant: str<'static>,
    pub(package) isa_default: i8, /// default `ISAS` index when `--arch` is omitted (-1 = host ISA)
    pub(package) sdk: u8, /// cross-toolchain kind (`SDK_*`)
    pub(package) sysroot: u8, /// sysroot header/library layout (`SYSROOT_*`)
    pub(package) darwin: bool,
    pub(package) own_libc: bool, /// libc/libm provided by `std::rt` instead of system
    pub(package) exe_suffix: str<'static>,
    pub(package) shared_prefix: str<'static>,
    pub(package) shared_suffix: str<'static>,
    pub(package) libm: str<'static>,
    pub(package) c_std: str<'static>, /// extra C dialect flag with leading space; empty for default
    pub(package) c_defines: str<'static>, /// extra C `-D` flags with leading spaces
    pub(package) exe_link: str<'static>, /// extra executable link flags with leading spaces
    pub(package) ndk_host: str<'static>,
}

/// Debug-info format descriptor (`dwarf` or `codeview`).
pub(package) struct Debug {
    pub(package) name: str<'static>,
}

pub(package) const DIT_NONE: u8 = 0;
pub(package) const DIT_ALWAYS: u8 = 1;
pub(package) const DIT_HWCAP: u8 = 2;
// Linux `arch/arm64/include/uapi/asm/hwcap.h`: HWCAP_DIT and HWCAP_SVE bits in AT_HWCAP.
pub(package) const DIT_HWCAP_BIT: u64 = 1u64 << 24;
pub(package) const SVE_HWCAP_BIT: u64 = 1u64 << 22;

/// Complete target row combining `Isa`, `CallConv`, `ObjFormat`, `Os`, `Debug`, ABI widths, and CPU feature sets.
pub(package) struct Target {
    pub(package) isa: u8,
    pub(package) cc: u8,
    pub(package) obj: u8,
    pub(package) os: u8,
    pub(package) debug: u8,
    pub(package) triple: str<'static>,
    pub(package) long_bytes: u8,
    pub(package) long_double_bits: u8,
    pub(package) big_endian: bool,
    pub(package) red_zone: u16,
    pub(package) page_bytes: u32,
    pub(package) features: cf::CpuFeatureSet, /// baseline features closed under `implies`
    pub(package) never: cf::CpuFeatureSet, /// features absent on all hardware for this target
    /// Semicolon-separated runtime dispatch feature levels beyond `features`; empty if none.
    pub(package) run_time: str<'static>,
    /// `[hwcap, hwcap2]` masks for up to four `run_time` levels (zeros if none).
    pub(package) run_time_hwcap: [u64; 8],
    pub(package) outline_atomics: bool, /// pass `-moutline-atomics` to C backend when LSE is absent
    pub(package) dit: u8, /// PSTATE.DIT policy for `@constant_time` (`DIT_*`)
    pub(package) sve_hwcap: bool, /// probe `SVE_HWCAP_BIT` at startup into `__sc_sve`
    pub(package) mcpu: str<'static>, /// `-mcpu` override when features exceed baseline; empty uses `-march`
    pub(package) apple_sdk: str<'static>,
    pub(package) cenv: u8, /// row index in `bindgen::ctarget_data::ROWS`
    pub(package) release_asset: str<'static>,
    pub(package) sw_prefetch: bool, /// enable indirect gather/scatter software prefetch insertion
}

pub(package) const SDK_NONE: u8 = 0;
pub(package) const SDK_XCRUN: u8 = 1;
pub(package) const SDK_NDK: u8 = 2;
pub(package) const SDK_WASI: u8 = 3;

pub(package) const SYSROOT_APPLE: u8 = 0;
pub(package) const SYSROOT_LINUX: u8 = 1;
pub(package) const SYSROOT_ANDROID: u8 = 2;
pub(package) const SYSROOT_MINGW: u8 = 3;
pub(package) const SYSROOT_WASI: u8 = 4;

pub(package) const SEC_PLAIN: u8 = 0; /// letters, digits, `_`, `.`, and `$`
pub(package) const SEC_MACHO: u8 = 1; /// `segment,section` plus up to 3 parts, each <= 16 bytes
pub(package) const SEC_DATA_ONLY: u8 = 2; /// plain data section name; all functions stay in code section

pub(package) const EXP_VERSION_SCRIPT: u8 = 0;
pub(package) const EXP_MACHO: u8 = 1;
pub(package) const EXP_COFF: u8 = 2;

pub(package) const ISAS: [Isa; 3] = [
    Isa {
        name: "x86_64",
        variant: "X86_64",
        ptr_bytes: 8,
        fn_features: true,
        levels: true,
        ext_flags: false,
        naked: true,
        return_address: true,
        mask_fold: false,
        scalar_fma: false,
        merge_apart: false,
        vector_bytes: 16,
        vector_ops: 1,
        vector_mulh: 6,
        vector_float: true,
        vector_round: false,
        vector_round_away: false,
        popcount: false,
        ret_regs: 32,
        mul_high: true,
        bswap: true,
        bitrev: false,
        vector_ucmp: false,
        ccmp: false,
        post_index: false,
        store_pair: false,
        fill_inline: true,
        wide_counters: true,
        arg_copy: 0xFFFFFFFF,
        vector_copies: 2,
        tight_regs: true,
        vector_accs: 8,
        vector_homes: 8,
        vector_homes_calls: 6,
        vector_temps: 6,
        vector_sat: 3,
        vector_absd: 3,
        vector_bits: 0x0E0000,
        mask_bits: true,
        cmp_bits: true,
        lane_insert: false,
        lane_mem: false,
        vminnum: 3,
        vector_perm3: 0,
        vector_ld3: 0,
        const_time: "aesdec aesdeclast aesenc aesenclast aesimc aeskeygenassist pclmulqdq sha1msg1 sha1msg2 sha1nexte sha1rnds4 sha256msg1 sha256msg2 sha256rnds2 vsha512msg1 vsha512msg2 vsha512rnds2 movdqu palignr movaps",
        bit_ct: false,
        vector_sumw: 0x8,
        vector_mulw: 0x4,
        vector_dot: 0x200,
        access_pairs: false,
        sum_trees: false,
        vector_reduce: 0,
        pairs: true,
        half_cvt: false,
        switch_tree: true,
        switch_tables: true,
        simd_backend: "x86_64",
        intrinsics: "immintrin.h x86intrin.h",
    },
    Isa {
        name: "aarch64",
        variant: "AArch64",
        ptr_bytes: 8,
        fn_features: true,
        levels: false,
        ext_flags: true,
        naked: true,
        return_address: true,
        mask_fold: true,
        scalar_fma: true,
        merge_apart: false,
        vector_bytes: 16,
        vector_ops: 2,
        vector_mulh: 7,
        vector_float: true,
        vector_round: true,
        vector_round_away: true,
        popcount: false,
        ret_regs: 32,
        mul_high: true,
        bswap: true,
        bitrev: true,
        vector_ucmp: true,
        ccmp: true,
        post_index: true,
        store_pair: true,
        fill_inline: true,
        wide_counters: false,
        arg_copy: 16,
        vector_copies: 2,
        tight_regs: false,
        vector_accs: 16,
        vector_homes: 20,
        vector_homes_calls: 20,
        vector_temps: 10,
        vector_sat: 7,
        vector_absd: 7,
        vector_bits: 0x0E0F07,
        mask_bits: false,
        cmp_bits: false,
        lane_insert: true,
        lane_mem: false,
        vminnum: 2,
        vector_perm3: 9,
        vector_ld3: 3,
        const_time: "abs adc adcs add addhn addhn2 addp adds addv aesd aese aesimc aesmc and ands asrv bcax bfm bic bics bif bit bsl ccmn ccmp cfinv cls clz cmeq cmge cmgt cmhi cmhs cmle cmlt cmtst cnt crc32b crc32cb crc32ch crc32cw crc32cx crc32h crc32w crc32x csel csinc csinv csneg ctz dup eon eor eor3 ext extr fcsel ins ld1 ld1r ld2 ld2r ld3 ld3r ld4 ld4r ldnp ldp ldpsw ldr ldrb ldrh ldrsb ldrsh ldrsw ldur ldurb ldurh ldursb ldursh ldursw lslv lsrv luti2 luti4 madd mla mls movk msub mul neg not orn orr pmul pmull pmull2 raddhn raddhn2 rax1 rbit rev rev16 rev32 rev64 rmif rorv rshrn rshrn2 rsubhn rsubhn2 saba sabal sabal2 sabd sabdl sabdl2 sadalp saddl saddl2 saddlp saddlv saddw saddw2 sbc sbcs sbfm sdot setf16 setf8 sha1c sha1h sha1m sha1p sha1su0 sha1su1 sha256h sha256h2 sha256su0 sha256su1 sha512h sha512h2 sha512su0 sha512su1 shadd shl shll shll2 shrn shrn2 shsub sli sm3partw1 sm3partw2 sm3ss1 sm3tt1a sm3tt1b sm3tt2a sm3tt2b sm4e sm4ekey smaddl smax smaxp smaxv smin sminp sminv smlal smlal2 smlsl smlsl2 smmla smov smsubl smulh smull smull2 sqdmulh sqrdmlah sqrdmulh sri srshr srsra sshl sshll sshll2 sshr ssra ssubl ssubl2 ssubw ssubw2 st1 st2 st3 st4 stnp stp str strb strh stur sturb sturh sub subhn subhn2 subs sudot tbl tbx trn1 trn2 uaba uabal uabal2 uabd uabdl uabdl2 uadalp uaddl uaddl2 uaddlp uaddlv uaddw uaddw2 ubfm udot uhadd uhsub umaddl umax umaxp umaxv umin uminp uminv umlal umlal2 umlsl umlsl2 ummla umov umsubl umulh umull umull2 urshr ursra usdot ushl ushll ushll2 ushr usmmla usra usubl usubl2 usubw usubw2 uzp1 uzp2 xar xtn xtn2 zip1 zip2 mov mvn cmp cmn tst lsl lsr asr ror sxtb sxth sxtw uxtb uxth cset csetm cinc cinv cneg",
        bit_ct: true,
        vector_sumw: 0x8CE,
        vector_mulw: 0x707,
        vector_dot: 0,
        access_pairs: true,
        sum_trees: true,
        vector_reduce: 0,
        pairs: true,
        half_cvt: true,
        switch_tree: true,
        switch_tables: true,
        simd_backend: "aarch64",
        intrinsics: "arm_neon.h arm_acle.h arm_sve.h arm_sme.h",
    },
    Isa {
        name: "wasm32",
        variant: "Wasm32",
        ptr_bytes: 4,
        fn_features: false,
        levels: false,
        ext_flags: false,
        naked: false,
        return_address: false,
        mask_fold: false,
        scalar_fma: false,
        merge_apart: true,
        vector_bytes: 16,
        vector_ops: 1,
        vector_mulh: 7,
        vector_float: true,
        vector_round: true,
        vector_round_away: false,
        popcount: true,
        ret_regs: 0,
        mul_high: false,
        bswap: true,
        bitrev: false,
        vector_ucmp: true,
        ccmp: false,
        post_index: false,
        store_pair: false,
        fill_inline: true,
        wide_counters: false,
        arg_copy: 0,
        vector_copies: 2,
        tight_regs: false,
        vector_accs: 8,
        vector_homes: 8,
        vector_homes_calls: 8,
        vector_temps: 6,
        vector_sat: 3,
        vector_absd: 7,
        vector_bits: 0x0E0700,
        mask_bits: false,
        cmp_bits: true,
        lane_insert: true,
        lane_mem: true,
        vminnum: 1,
        vector_perm3: 2,
        vector_ld3: 0,
        const_time: "",
        bit_ct: true,
        vector_sumw: 0x8CE,
        vector_mulw: 0x707,
        vector_dot: 0x301,
        access_pairs: false,
        sum_trees: false,
        vector_reduce: 4,
        pairs: true,
        half_cvt: false,
        switch_tree: true,
        switch_tables: false,
        simd_backend: "wasm",
        intrinsics: "wasm_simd128.h",
    },
];

pub(package) const CALLCONVS: [CallConv; 6] = [
    CallConv { name: "sysv", va_list_bytes: 24, vector_copies: 0, hfa_regs: false, arg_copy: 0, c_ret_regs: 16 },
    CallConv { name: "win64", va_list_bytes: 8, vector_copies: 2, hfa_regs: false, arg_copy: 16, c_ret_regs: 8 },
    CallConv { name: "aapcs64", va_list_bytes: 32, vector_copies: 0, hfa_regs: true, arg_copy: 0, c_ret_regs: 16 },
    CallConv { name: "apple-aapcs64", va_list_bytes: 8, vector_copies: 0, hfa_regs: true, arg_copy: 0, c_ret_regs: 16 },
    CallConv { name: "win-aapcs64", va_list_bytes: 8, vector_copies: 0, hfa_regs: true, arg_copy: 0, c_ret_regs: 16 },
    CallConv { name: "wasm-c", va_list_bytes: 4, vector_copies: 0, hfa_regs: false, arg_copy: 0, c_ret_regs: 0 },
];

pub(package) const OBJFORMATS: [ObjFormat; 4] = [
    ObjFormat {
        name: "elf",
        sections: SEC_PLAIN,
        hidden: true,
        pic: true,
        soname: "-Wl,-soname,",
        export_list: EXP_VERSION_SCRIPT,
    },
    ObjFormat {
        name: "macho",
        sections: SEC_MACHO,
        hidden: true,
        pic: true,
        soname: "-Wl,-install_name,@rpath/",
        export_list: EXP_MACHO,
    },
    ObjFormat { name: "coff", sections: SEC_PLAIN, hidden: false, pic: false, soname: "", export_list: EXP_COFF },
    ObjFormat {
        name: "wasm",
        sections: SEC_DATA_ONLY,
        hidden: true,
        pic: true,
        soname: "",
        export_list: EXP_VERSION_SCRIPT,
    },
];

// Append-only: indices define `@platform` mask bits and `std::target::Platform` discriminants.
pub(package) const OSES: [Os; 6] = [
    Os {
        name: "windows",
        variant: "Windows",
        isa_default: -1,
        sdk: SDK_NONE,
        sysroot: SYSROOT_MINGW,
        darwin: false,
        own_libc: false,
        exe_suffix: ".exe",
        shared_prefix: "",
        shared_suffix: ".dll",
        libm: "",
        c_std: " -std=gnu11",
        c_defines: " -D_WIN32_WINNT=0x0A00",
        exe_link: " -Wl,--stack,8388608",
        ndk_host: "windows-x86_64",
    },
    Os {
        name: "macos",
        variant: "MacOS",
        isa_default: -1,
        sdk: SDK_NONE,
        sysroot: SYSROOT_APPLE,
        darwin: true,
        own_libc: false,
        exe_suffix: "",
        shared_prefix: "lib",
        shared_suffix: ".dylib",
        libm: "-lm",
        c_std: "",
        c_defines: "",
        exe_link: "",
        ndk_host: "darwin-x86_64",
    },
    Os {
        name: "linux",
        variant: "Linux",
        isa_default: -1,
        sdk: SDK_NONE,
        sysroot: SYSROOT_LINUX,
        darwin: false,
        own_libc: false,
        exe_suffix: "",
        shared_prefix: "lib",
        shared_suffix: ".so",
        libm: "-lm",
        c_std: "",
        c_defines: "",
        exe_link: "",
        ndk_host: "linux-x86_64",
    },
    Os {
        name: "wasm",
        variant: "Wasm",
        isa_default: 2,
        sdk: SDK_WASI,
        sysroot: SYSROOT_WASI,
        darwin: false,
        own_libc: true,
        exe_suffix: "",
        shared_prefix: "",
        shared_suffix: ".wasm",
        libm: "",
        c_std: "",
        c_defines: "",
        exe_link: " -Wl,-z,stack-size=8388608 -Wl,--stack-first",
        ndk_host: "linux-x86_64",
    },
    Os {
        name: "ios",
        variant: "IOS",
        isa_default: 1,
        sdk: SDK_XCRUN,
        sysroot: SYSROOT_APPLE,
        darwin: true,
        own_libc: false,
        exe_suffix: "",
        shared_prefix: "lib",
        shared_suffix: ".dylib",
        libm: "-lm",
        c_std: "",
        c_defines: "",
        exe_link: "",
        ndk_host: "linux-x86_64",
    },
    Os {
        name: "android",
        variant: "Android",
        isa_default: 1,
        sdk: SDK_NDK,
        sysroot: SYSROOT_ANDROID,
        darwin: false,
        own_libc: false,
        exe_suffix: "",
        shared_prefix: "lib",
        shared_suffix: ".so",
        libm: "-lm",
        c_std: "",
        c_defines: "",
        exe_link: "",
        ndk_host: "linux-x86_64",
    },
];

pub(package) const DEBUGS: [Debug; 1] = [Debug { name: "dwarf" }];

const ISA_X86: u8 = 0;
const ISA_A64: u8 = 1;
const ISA_WASM: u8 = 2;
const CC_SYSV: u8 = 0;
const CC_WIN64: u8 = 1;
const CC_AAPCS: u8 = 2;
const CC_APPLE: u8 = 3;
const CC_WIN_A64: u8 = 4;
const CC_WASM: u8 = 5;
const OBJ_ELF: u8 = 0;
const OBJ_MACHO: u8 = 1;
const OBJ_COFF: u8 = 2;
pub(package) const OBJ_WASM: u8 = 3;
const OS_WINDOWS: u8 = 0;
const OS_MACOS: u8 = 1;
const OS_LINUX: u8 = 2;
const OS_WASI: u8 = 3;
const OS_IOS: u8 = 4;
const OS_ANDROID: u8 = 5;
const NO_FEATURES: cf::CpuFeatureSet = cf::CpuFeatureSet { w: [0, 0] };

const fn feats(names: str<'static>, isa: u8) cf::CpuFeatureSet {
    return cf::close(named(names, isa));
}

const fn named(names: str<'static>, isa: u8) cf::CpuFeatureSet {
    let mut s = NO_FEATURES;
    let mut a: usize = 0;
    for i in 0..names.len() + 1 {
        if i < names.len() && names.byte_at(i) != b' ' {
            continue;
        }
        if i > a {
            let k = cf::find(names.slice(a, i), isa);
            assert(k >= 0 && cf::row(k as usize).arch == isa as i32, "a target names features of its instruction set");
            s = cf::with(s, k as usize);
        }
        a = i + 1;
    }
    return s;
}

const fn row(isa: u8, cc: u8, obj: u8, os: u8, triple: str<'static>, cenv: u8) Target {
    return Target {
        isa: isa,
        cc: cc,
        obj: obj,
        os: os,
        debug: 0,
        triple: triple,
        long_bytes: 8,
        long_double_bits: 128,
        big_endian: false,
        red_zone: 0,
        page_bytes: 4096,
        features: NO_FEATURES,
        never: NO_FEATURES,
        run_time: "",
        run_time_hwcap: [0, 0, 0, 0, 0, 0, 0, 0],
        outline_atomics: false,
        dit: DIT_NONE,
        sve_hwcap: false,
        mcpu: "",
        apple_sdk: "",
        cenv: cenv,
        release_asset: "",
        sw_prefetch: false,
    };
}

const fn x86(t: Target, features: str<'static>) Target {
    let mut r = t;
    r.long_double_bits = 80;
    r.red_zone = 128;
    r.features = feats(features, ISA_X86);
    r.sw_prefetch = true;
    return r;
}

const fn a64(t: Target, features: str<'static>) Target {
    let mut r = t;
    r.features = feats(features, ISA_A64);
    r.sw_prefetch = true;
    return r;
}

const fn apple(t: Target, sdk: str<'static>) Target {
    let mut r = t;
    r.apple_sdk = sdk;
    if r.isa == ISA_A64 {
        r.long_double_bits = 64;
        r.red_zone = 128;
        r.page_bytes = 16384;
        r.never = named("sve sve2", ISA_A64);
        r.sw_prefetch = false;
    }
    return r;
}

// Baselines: macOS aarch64 assumes Apple M1 (`apple-m1`); iOS aarch64 assumes A7 (iOS 13 floor);
// macOS x86_64 and iOS simulator stop at `core2` (Darwin GCC / pre-10.12 floor); Android x86_64
// assumes ABI SSE4.2 + POPCNT; wasm32 assumes SIMD128.
const fn targets() [Target; 11] {
    let mut mac_a64 = apple(
        a64(
            row(ISA_A64, CC_APPLE, OBJ_MACHO, OS_MACOS, "arm64-apple-macos11.0", 1),
            "neon fp16 dotprod rdm aes pmull sha2 sha3 sha512 crc lse rcpc",
        ),
        "MacOSX",
    );
    mac_a64.mcpu = "apple-m1";
    mac_a64.dit = DIT_ALWAYS;
    mac_a64.release_asset = "super-c-macos-arm64.tar.gz";
    let ios_x86 = apple(
        x86(
            row(ISA_X86, CC_SYSV, OBJ_MACHO, OS_IOS, "x86_64-apple-ios13.0-simulator", 2),
            "sse2 sse3 ssse3 cx16 lahf-sahf",
        ),
        "iPhoneSimulator",
    );
    let ios_a64 = apple(
        a64(row(ISA_A64, CC_APPLE, OBJ_MACHO, OS_IOS, "arm64-apple-ios13.0", 3), "neon aes pmull sha2"),
        "iPhoneOS",
    );
    let mut linux_x86 = x86(row(ISA_X86, CC_SYSV, OBJ_ELF, OS_LINUX, "x86_64-unknown-linux-gnu", 4), "sse2");
    linux_x86.release_asset = "super-c-linux-x86_64.tar.gz";
    let mut linux_a64 = a64(row(ISA_A64, CC_AAPCS, OBJ_ELF, OS_LINUX, "aarch64-unknown-linux-gnu", 5), "neon");
    linux_a64.release_asset = "super-c-linux-aarch64.tar.gz";
    // Strictly nested ARM64 runtime tiers: v8.1/8.2 atomics -> v8.2 vector (dotprod+fp16) -> SVE -> CSSC.
    // Linux `asm/hwcap.h`: CRC32 (7), ATOMICS (8), FPHP (9), ASIMDHP (10), ASIMDRDM (12), LRCPC (15), ASIMDDP (20), SVE (22); HWCAP2_CSSC (34).
    let a64_v81: u64 = 1u64 << 7 | 1u64 << 8 | 1u64 << 12 | 1u64 << 15;
    let a64_v82_vec: u64 = a64_v81 | 1u64 << 9 | 1u64 << 10 | 1u64 << 20;
    let a64_sve: u64 = a64_v82_vec | 1u64 << 22;
    linux_a64.run_time = "+lse,+rcpc;+lse,+rcpc,+dotprod,+fp16;+lse,+rcpc,+dotprod,+fp16,+sve;+lse,+rcpc,+dotprod,+fp16,+sve,+cssc";
    linux_a64.run_time_hwcap = [a64_v81, 0, a64_v82_vec, 0, a64_sve, 0, a64_sve, 1u64 << 34];
    linux_a64.dit = DIT_HWCAP;
    linux_a64.sve_hwcap = true;
    let mut android_x86 = x86(
        row(ISA_X86, CC_SYSV, OBJ_ELF, OS_ANDROID, "x86_64-linux-android24", 6),
        "sse2 sse3 ssse3 sse4.1 sse4.2 popcnt cx16",
    );
    android_x86.long_double_bits = 128;
    let mut android_a64 = a64(row(ISA_A64, CC_AAPCS, OBJ_ELF, OS_ANDROID, "aarch64-linux-android24", 7), "neon");
    android_a64.run_time = "+lse,+rcpc;+lse,+rcpc,+dotprod,+fp16";
    android_a64.run_time_hwcap = [a64_v81, 0, a64_v82_vec, 0, 0, 0, 0, 0];
    let mut win_x86 = x86(row(ISA_X86, CC_WIN64, OBJ_COFF, OS_WINDOWS, "x86_64-w64-mingw32", 8), "sse2");
    win_x86.long_bytes = 4;
    win_x86.red_zone = 0;
    win_x86.release_asset = "super-c-windows-x86_64.zip";
    let mut win_a64 = a64(row(ISA_A64, CC_WIN_A64, OBJ_COFF, OS_WINDOWS, "aarch64-w64-mingw32", 9), "neon");
    win_a64.long_bytes = 4;
    win_a64.long_double_bits = 64;
    win_a64.outline_atomics = true;
    win_a64.run_time = "+lse,+rcpc;+lse,+rcpc,+dotprod,+fp16";
    let mut wasm = row(ISA_WASM, CC_WASM, OBJ_WASM, OS_WASI, "wasm32-wasip1", 10);
    wasm.features = feats("simd128", ISA_WASM);
    wasm.long_bytes = 4;
    wasm.page_bytes = 65536;
    wasm.release_asset = "super-c-wasm32-wasip1.tar.gz";
    return [
        apple(
            x86(
                row(ISA_X86, CC_SYSV, OBJ_MACHO, OS_MACOS, "x86_64-apple-macos11.0", 0),
                "sse2 sse3 ssse3 cx16 lahf-sahf",
            ),
            "MacOSX",
        ),
        mac_a64,
        ios_x86,
        ios_a64,
        linux_x86,
        linux_a64,
        android_x86,
        android_a64,
        win_x86,
        win_a64,
        wasm,
    ];
}

pub(package) const TARGETS: [Target; 11] = targets();

/// Return the `TARGETS` index for `(os, isa)`, or -1 if unsupported.
pub(package) const fn find(os: i32, isa: i32) i32 {
    let t: []Target = TARGETS;
    for i in 0..t.len() {
        if t[i].os as i32 == os && t[i].isa as i32 == isa {
            return i as i32;
        }
    }
    return -1;
}

pub(package) const fn target_of(os: i32, isa: i32) Option<Target> {
    let k = find(os, isa);
    if k < 0 {
        return None;
    }
    let t: []Target = TARGETS;
    return Some(t[k as usize]);
}

// Fallback when `--arch` is absent and no host decides it: 64-bit with no ISA-specific features.
const UNKNOWN_ISA: Isa = Isa {
    name: "",
    variant: "",
    ptr_bytes: 8,
    fn_features: true,
    levels: false,
    ext_flags: false,
    naked: true,
    return_address: true,
    mask_fold: false,
    merge_apart: false,
    vector_bytes: 0,
    vector_ops: 0,
    vector_mulh: 0,
    vector_float: false,
    vector_round: false,
    vector_round_away: false,
    popcount: false,
    ret_regs: 0,
    mul_high: false,
    bswap: false,
    bitrev: false,
    vector_ucmp: true,
    ccmp: false,
    post_index: false,
    store_pair: false,
    fill_inline: false,
    wide_counters: false,
    arg_copy: 0,
    vector_copies: 4,
    tight_regs: false,
    vector_accs: 0,
    vector_homes: 0,
    vector_homes_calls: 0,
    vector_temps: 0,
    vector_sat: 0,
    vector_absd: 0,
    vector_bits: 0,
    mask_bits: false,
    cmp_bits: false,
    lane_insert: false,
    lane_mem: false,
    vminnum: 0,
    vector_perm3: 0,
    vector_ld3: 0,
    const_time: "",
    bit_ct: false,
    vector_sumw: 0,
    vector_mulw: 0,
    vector_dot: 0,
    access_pairs: false,
    sum_trees: false,
    vector_reduce: 0,
    pairs: false,
    half_cvt: false,
    switch_tree: false,
    switch_tables: false,
    simd_backend: "",
    intrinsics: "",
};

pub(package) const fn isa(isa: i32) Isa {
    let t: []Isa = ISAS;
    if isa < 0 || isa as usize >= t.len() {
        return UNKNOWN_ISA;
    }
    return t[isa as usize];
}

pub(package) const fn os(os: i32) Os {
    let t: []Os = OSES;
    return t[os as usize];
}

pub(package) const fn callconv_of(os: i32, isa: i32) CallConv {
    let c: []CallConv = CALLCONVS;
    let i = find(os, isa);
    if i < 0 {
        return c[0];
    }
    let t: []Target = TARGETS;
    return c[t[i as usize].cc as usize];
}

pub(package) const fn obj_of(os: i32) ObjFormat {
    let t: []Target = TARGETS;
    let f: []ObjFormat = OBJFORMATS;
    for i in 0..t.len() {
        if t[i].os as i32 == os {
            return f[t[i].obj as usize];
        }
    }
    return f[OBJ_ELF as usize];
}

const fn os_words(variant: bool) [str<'static>; 6] {
    let t: []Os = OSES;
    let mut r: [str<'static>; 6] = [""; 6];
    for i in 0..t.len() {
        r[i] = if variant {
            t[i].variant
        } else {
            t[i].name
        };
    }
    return r;
}

const fn isa_words(variant: bool) [str<'static>; 3] {
    let t: []Isa = ISAS;
    let mut r: [str<'static>; 3] = [""; 3];
    for i in 0..t.len() {
        r[i] = if variant {
            t[i].variant
        } else {
            t[i].name
        };
    }
    return r;
}

const OS_NAMES: [str<'static>; 6] = os_words(false);
const OS_VARIANTS: [str<'static>; 6] = os_words(true);
const ISA_NAMES: [str<'static>; 3] = isa_words(false);
const ISA_VARIANTS: [str<'static>; 3] = isa_words(true);

pub(package) const fn axis_names(is_isa: bool) Slice<'static, str<'static>> {
    if is_isa {
        return ISA_NAMES;
    }
    return OS_NAMES;
}

pub(package) const fn axis_variants(is_isa: bool) Slice<'static, str<'static>> {
    if is_isa {
        return ISA_VARIANTS;
    }
    return OS_VARIANTS;
}

/// Return the index of `name` on the `@arch` (`is_isa`) or `@platform` axis, or -1 if unknown.
pub(package) const fn axis_index(name: str, is_isa: bool) i32 {
    let ns = axis_names(is_isa);
    for i in 0..ns.len() {
        if ns[i] == name {
            return i as i32;
        }
    }
    return -1;
}

pub(package) fn axis_list(is_isa: bool) String {
    let ns = axis_names(is_isa);
    let n = ns.len();
    let mut s = String::new();
    for i in 0..n {
        if i != 0 {
            s.push_str(
                if n > 2 {
                    ", "
                } else {
                    " "
                },
            );
        }
        if i + 1 == n && n > 1 {
            s.push_str("or ");
        }
        s.push_str(ns[i]);
    }
    return s;
}

pub(package) const fn baseline(os: i32, isa: i32) cf::CpuFeatureSet {
    return switch target_of(os, isa) {
        Some(t) => t.features,
        None => NO_FEATURES,
    };
}

pub(package) const fn baseline_everywhere(k: usize, isa: i32) bool {
    let t: []Target = TARGETS;
    for i in 0..t.len() {
        if t[i].isa as i32 == isa && !cf::has(t[i].features, k) {
            return false;
        }
    }
    return true;
}

/// Predefined non-implementation-namespace C macros undefined under strict `-std=cN`.
pub(package) const STRICT_UNDEFINED: [str<'static>; 5] = ["linux", "unix", "WIN32", "WIN64", "WINNT"];

pub(package) const fn host_os() i32 {
    return PLATFORM as i32;
}

pub(package) const fn host_isa() i32 {
    return ARCH as i32;
}

pub(package) const fn asm_lower(c: u8) u8 {
    if c >= b'A' && c <= b'Z' {
        return c + 32;
    }
    return c;
}

pub(package) const fn asm_ws(s: str, i: &mut usize) {
    while *i < s.len() && (s.byte_at(*i) == b' ' || s.byte_at(*i) == b'\t') {
        *i += 1;
    }
}

pub(package) const fn asm_eat(s: str, i: &mut usize, c: u8) bool {
    let mut j = *i;
    asm_ws(s, &mut j);
    if j < s.len() && s.byte_at(j) == c {
        *i = j + 1;
        return true;
    }
    return false;
}

pub(package) const fn asm_is_ident(c: u8, first: bool, allow_at: bool) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_' || c == b'.' || c == b'$' || allow_at && c == b'@' || !first && c >= b'0' && c <= b'9';
}

pub(package) const fn asm_word<'a>(s: str<'a>, i: &mut usize, allow_at: bool) str<'a> {
    asm_ws(s, i);
    let st = *i;
    while *i < s.len() && asm_is_ident(s.byte_at(*i), *i == st, allow_at) {
        *i += 1;
    }
    return s.slice(st, *i);
}

pub(package) const fn asm_int(
    s: str,
    i: &mut usize,
    out: &mut i64,
    allow_ws: bool,
    allow_hash: bool,
    allow_sign: bool,
    allow_bin: bool,
    allow_at: bool,
) bool {
    let mut j = *i;
    if allow_ws {
        asm_ws(s, &mut j);
    }
    if allow_hash && j < s.len() && s.byte_at(j) == b'#' {
        j += 1;
        asm_ws(s, &mut j);
    }
    let mut neg = false;
    if allow_sign && j < s.len() && (s.byte_at(j) == b'-' || s.byte_at(j) == b'+') {
        neg = s.byte_at(j) == b'-';
        j += 1;
    }
    let mut radix: u64 = 10;
    if j + 1 < s.len() && s.byte_at(j) == b'0' && asm_lower(s.byte_at(j + 1)) == b'x' {
        radix = 16;
        j += 2;
    } else if allow_bin && j + 2 < s.len() && s.byte_at(j) == b'0' && asm_lower(s.byte_at(j + 1)) == b'b' && (s.byte_at(
        j + 2,
    ) == b'0' || s.byte_at(j + 2) == b'1') {
        radix = 2;
        j += 2;
    }
    let st = j;
    let mut v: u64 = 0;
    while j < s.len() {
        let c = asm_lower(s.byte_at(j));
        let d: u64 = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if c >= b'a' && c <= b'f' {
            c - b'a' + 10
        } else {
            99u64
        };
        if d >= radix {
            break;
        }
        v = v.wrapping_mul(radix).wrapping_add(d);
        j += 1;
    }
    if j == st || j < s.len() && asm_is_ident(s.byte_at(j), false, allow_at) {
        return false;
    }
    *out = if neg {
        (v as i64).wrapping_neg()
    } else {
        v as i64
    };
    *i = j;
    return true;
}
