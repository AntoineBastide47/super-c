// The target table: the only source of target facts. A target is one row of `TARGETS`, made of five
// parts: its instruction set (`Isa`), calling convention (`CallConv`), object format (`ObjFormat`),
// operating system (`Os`) and debug format (`Debug`), plus the C data model and the default CPU
// features. Shared code reads a row or a part, never a target name or index: a new target is a row,
// and a new part is a row of its part table. The `@platform` axis is `OSES` (a name's index is its
// mask bit), the `@arch` axis `ISAS`.
import ir::cpu_features as cf;

/// An instruction set: one `@arch` name.
pub(package) struct Isa {
    pub(package) name: str<'static>, // `@arch`, `--arch`
    pub(package) variant: str<'static>, // the `std::target::Arch` variant
    pub(package) ptr_bytes: u8,
    /// A function may enable features its build lacks (`@target_feature`, run-time dispatch). False on
    /// wasm32: a module validates as a whole, so features are per build.
    pub(package) fn_features: bool,
    /// Its features come in the x86-64 psABI levels (`x86-64-v3`), and builds dispatch over them.
    pub(package) levels: bool,
    /// A feature's C flag is an extension of one `-march`/`-mcpu` flag (`+dotprod`), not a flag of its own.
    pub(package) ext_flags: bool,
    /// Naked functions (`@unsafe(naked)`): a function without prologue or epilogue.
    pub(package) naked: bool,
    /// `frame.return_address` has a value; else it is null.
    pub(package) return_address: bool,
    /// The vector unit sums mask lanes faster than it extracts lane bits (Neon has no lane-bits
    /// instruction), so `count` of a comparison folds lane masks.
    pub(package) mask_fold: bool,
    /// Every processor of it has a scalar fused multiply-add (else only one with its feature `fma`).
    pub(package) scalar_fma: bool,
    /// The C compiler vectorizes a merged loop of loads and stores through two slices it cannot prove
    /// apart (wasm's does), so a vector load and store over different slices may share one loop.
    pub(package) merge_apart: bool,
    /// The bytes of a vector the native backend computes in one register, 0 when it computes vectors
    /// lane by lane in memory: the LIR vectorizer runs only with registers.
    pub(package) vector_bytes: u8,
    /// How the native backend converts a vector to one of the same lane count (an integer to a float of
    /// its width and back, an integer or a float to twice or half its width) and shifts each lane by its
    /// own amount (`lir::ir::Package::vops`): 0 lane by lane, 1 (x86-64, wasm32) in registers but a 64-bit
    /// integer to or from f64, an unsigned integer to or from a float, and a shift of 16-byte vectors or of
    /// lanes of 1, 2 or (arithmetic) 8 bytes (wasm32: every shift), 2 each in registers.
    pub(package) vector_ops: u8,
    /// The lane sizes whose vectors' high products the native backend computes in registers, a bit per size
    /// in bytes (1, 2, 4): `lir::ir::Package::vec_mulh`.
    pub(package) vector_mulh: u8,
    /// The native backend computes the absolute value, the fused multiply-add (with the processor's `fma`)
    /// and C's `fmin` and `fmax` of float vectors in registers: `lir::ir::Package::vfloat`.
    pub(package) vector_float: bool,
    /// The native backend rounds float vectors to an integer (floor, ceil, trunc) in registers on every
    /// processor (arm64's FRINT, wasm32's SIMD128); else only on one with SSE4.1 (x86-64's ROUNDPS):
    /// `lir::ir::Package::vround`.
    pub(package) vector_round: bool,
    /// The native backend rounds float vectors halfway away from zero in one instruction (arm64's FRINTA):
    /// `lir::ir::Package::vround_away`.
    pub(package) vector_round_away: bool,
    /// Every processor counts an integer's set bits in one instruction (wasm32's `popcnt`; x86-64 only with
    /// the `popcnt` feature): `lir::ir::Package::popcnt`.
    pub(package) popcount: bool,
    /// The largest aggregate result the native backend returns in registers, under every calling convention
    /// of the instruction set (`lir::ir::Package::ret_regs`): 32 bytes in up to four registers, none on wasm32.
    pub(package) ret_regs: u32,
    /// One instruction gives the high half of a 64-bit product (UMULH, MUL's rdx): the optimizer divides
    /// a 64-bit value by a constant with a product (`lir::ir::Package::mul_high`).
    pub(package) mul_high: bool,
    /// The bytes of an integer reverse in one instruction (REV, BSWAP) or a few (wasm32's rotates):
    /// `lir::ir::Package::bswap`.
    pub(package) bswap: bool,
    /// One instruction reverses the bits of an integer (RBIT): `lir::ir::Package::bitrev`.
    pub(package) bitrev: bool,
    /// The native backend compares integer lanes of vectors in registers as unsigned (Neon's CMHI; x86-64's
    /// SSE and AVX2 compare them as signed only): `lir::ir::Package::vucmp`.
    pub(package) vector_ucmp: bool,
    /// The native backend chains comparisons into conditional ones (CCMP), so an equality of several pairs
    /// is best their comparisons' `and`: `lir::ir::Package::ccmp`.
    pub(package) ccmp: bool,
    /// An access may step its base register by a constant (arm64's post-indexed forms), so a loop's
    /// counted addresses become pointers it steps: `lir::ir::Package::postinc`.
    pub(package) post_index: bool,
    /// One instruction stores two registers at adjacent places (arm64's STP), so the generator joins two
    /// stores of 0 of 8 bytes as one fill would: `lir::ir::Package::store_pairs`.
    pub(package) store_pair: bool,
    /// The generator stores the bytes of a fill of at most `codegen::place::MEM_INLINE` bytes itself:
    /// `lir::ir::Package::fill_inline`.
    pub(package) fill_inline: bool,
    /// A 32-bit operation clears its register's bits above and an address takes no zero-extended 32-bit
    /// index (x86-64), so a loop's 32-bit counter that an address reads extended is carried extended:
    /// `lir::ir::Package::wide_ivs`.
    pub(package) wide_counters: bool,
    /// The largest aggregate a call passes by value through a copy the backend makes (in registers, or
    /// on the stack), so the caller may pass the address of any bytes equal to it
    /// (`lir::ir::Package::arg_copy`): x86-64 copies each one (but under Microsoft x64, `CallConv.arg_copy`),
    /// arm64 those of at most 16 bytes (a larger one passes as its address), wasm none that passes as an
    /// address.
    pub(package) arg_copy: u32,
    /// The vector copies a vectorized loop interleaves on the target's cores but Apple's, which take 4
    /// (`lir::loops::Budgets.vector`): 2 on arm64 (Neoverse), x86-64 (16 XMM registers), and wasm32
    /// (each copy is code size, which a wasm module ships).
    pub(package) vector_copies: u32,
    /// The ISA has a tight allocatable register file (16 GP / 16 XMM on x86-64), so the driver uses
    /// tighter inline (`X64_SPEED`/`X64_FAST`) and loop-interleave/unswitch/version budgets to avoid
    /// register-spill explosions and I-cache bloat.
    pub(package) tight_regs: bool,
    /// The vector registers a vectorized loop's reductions hold over all its copies
    /// (`lir::ir::Package::vec_accs`): fewer copies interleave when theirs need more (a reduction of lanes
    /// several registers wide). 0 for no vectors.
    pub(package) vector_accs: u8,
    /// The vector registers the native generator's plan gives the values that live past their block (a
    /// loop's accumulators and the values it reads from before it), in a body that calls nothing that
    /// returns (`lir::ir::Package::vec_homes`; 0: no bound). x86-64: 8, the 14 registers a value may take
    /// (`x64gen` `VALLOC_SYSV`, or `VALLOC_WIN` with `vfix`) less the 6 an instruction with a vector result
    /// holds besides (`vneed`). arm64: 20, v8..v15 and 12 of v16..v29 (`a64gen` `plan_homes`' `vc`, `vs`).
    /// wasm32, whose generator gives every value a local: the x86-64 count, for the machines its engines
    /// compile for.
    pub(package) vector_homes: u8,
    /// `vector_homes` in a body with a call that returns and writes them: x86-64's 6 under System V
    /// (`x64gen` `VSCR_SYSV`, xmm8..xmm13).
    pub(package) vector_homes_calls: u8,
    /// The vector registers the generator keeps for the values a block makes and reads itself, besides the
    /// homes (`lir::ir::Package::vec_temps`): x86-64 6 (`vneed`), arm64 10 (v0..v7 and 2 of v16..v29).
    pub(package) vector_temps: u8,
    /// The lane sizes whose saturating sums and differences the native backend computes in registers, a bit
    /// per size in bytes (1, 2, 4): `lir::ir::Package::vec_sat`.
    pub(package) vector_sat: u8,
    /// The lane sizes whose absolute differences the native backend computes in registers:
    /// `lir::ir::Package::vec_absd`.
    pub(package) vector_absd: u8,
    /// Per bit operation the lane sizes whose results the native backend computes in registers, a bit per
    /// size in bytes: `clz` in bits 0 to 7, `popcnt` in 8 to 15, `bswap` in 16 to 23:
    /// `lir::ir::Package::vec_bits`. arm64 counts in CLZ, CNT and UADDLP, and swaps in REV16, REV32, REV64;
    /// wasm32 counts the set bits of lanes up to 4 bytes in `i8x16.popcnt` and pairwise sums, and swaps in
    /// `i8x16.shuffle`; x86-64 swaps in SSE2 (PSHUFLW, PSHUFHW and word shifts).
    pub(package) vector_bits: u32,
    /// The native backend makes the bits of a 16-byte lane mask of bytes (bit `k` for byte `k`) in one
    /// instruction: `lir::ir::Package::mask_bits`. x86-64 PMOVMSKB.
    pub(package) mask_bits: bool,
    /// The native backend makes the bits of a lane comparison (`lir::ir::mask_cmp`) in an operation no
    /// longer than the lane masks' AND with each lane's bit and their sum: `lir::ir::Package::cmp_bits`.
    /// x86-64 MOVMSK; wasm32 `bitmask`, one instruction on an x86-64 host and about the AND and the sum on
    /// an arm64 one. A scan's bits are another fact (`mask_bits`): there an arm64 host's `bitmask` is
    /// longer than the nibbles.
    pub(package) cmp_bits: bool,
    /// The native backend inserts a scalar into any lane of a vector in a register (arm64 INS, wasm32
    /// `replace_lane`): `lir::ir::Package::lane_insert`. x86-64's SSE2 inserts 2-byte lanes and lane 0 only.
    pub(package) lane_insert: bool,
    /// The native backend reads or writes one lane of a vector in a register at an address in one
    /// instruction (wasm32 `v128.load32_lane`, `v128.store32_lane`): `lir::ir::Package::lane_mem`. Else a
    /// masked access of lane 0 alone is the lane's scalar load or store (`lir::opt` `lane0_access`).
    pub(package) lane_mem: bool,
    /// How the native backend computes an IEEE 754-2019 minimumNumber or maximumNumber of float vectors in
    /// registers (`lir::ir::Package::vminnum`): 0 lane by lane; VMIN_EXACT by its SIMD_MIN and SIMD_MAX
    /// (wasm32); VMIN_QUIET by the C `fmin` and `fmax` of a number and a quieted operand (arm64 `fminnm`,
    /// which orders -0 below +0 and gives a NaN for a signaling one); VMIN_NUM by the C `fmin` and `fmax`
    /// of a number and any operand (x86-64: the packed form gives the number for a NaN of either kind).
    pub(package) vminnum: u8,
    /// The instructions a permutation of the lanes of up to three vectors takes in registers, 0 for none:
    /// `lir::ir::Package::vec_perm3`. arm64 9 (per vector an index table's ADRP and LDR, and TBL or TBX),
    /// wasm32 2 (two `i8x16.shuffle`); x86-64 0, 9 with SSSE3 (`emit::cemit`, PSHUFB).
    pub(package) vector_perm3: u8,
    /// The instructions a group-of-3 load's field takes, 0 for a permutation (`vector_perm3`) after the
    /// loads: `lir::ir::Package::vec_ld3`. arm64 3 (the address, LD3, the field's move).
    pub(package) vector_ld3: u8,
    /// The instructions whose timing the vendor documents as independent of their data (Arm's DIT list,
    /// the architecture's DIT register, with the aliases of listed ones; Intel's Data Operand Independent
    /// Timing list, and `movaps`, the register copy the generator emits between any two instructions): an
    /// intrinsic whose template uses these alone is an operation on secrets (`lir::ct`,
    /// `intrin::constant_time`). Space-separated, lowercase; an x86-64 VEX form is its legacy mnemonic
    /// with `v` before it.
    pub(package) const_time: str<'static>,
    /// Whether `O_CLZ`/`O_CTZ` lower to branchless constant-time instructions on this ISA (`lir::ct`).
    pub(package) bit_ct: bool,
    /// The widening sums of lanes into wider lanes the native backend computes in registers, a bit per pair
    /// of sizes (`lir::loops::sumw_bit`): `lir::ir::Package::vec_sumw`. arm64 widens any lanes (UADDLP,
    /// UADALP); x86-64 bytes into 8-byte lanes (PSADBW).
    pub(package) vector_sumw: u16,
    /// The widening products of lanes the native backend computes in registers, a bit per operand lane size
    /// in bytes, unsigned in bits 0 to 7 and signed in 8 to 15: `lir::ir::Package::vec_mulw`. arm64 and
    /// wasm32 multiply any lanes up to 4 bytes (SMULL, UMULL; `extmul`); x86-64 4-byte ones unsigned
    /// (PMULUDQ), signed with SSE4.1 (PMULDQ, `lir::ir::Package::vec_mulw` from the build's features).
    pub(package) vector_mulw: u16,
    /// The dot products of lanes the native backend computes in registers (`O_VDOT`), a bit per operand
    /// lane size in bytes, unsigned in bits 0 to 7 and signed in 8 to 15: `lir::ir::Package::vec_dot`.
    /// x86-64 and wasm32 sum pairs of signed 2-byte products into 4-byte lanes (PMADDWD,
    /// `i32x4.dot_i16x8_s`); arm64 sums fours of 1-byte ones with FEAT_DotProd (SDOT, UDOT; `emit::cemit`).
    pub(package) vector_dot: u16,
    /// Two accesses of adjacent bytes through one address are one instruction (arm64's `ldp`, `stp`):
    /// `lir::ir::Package::apairs`.
    pub(package) access_pairs: bool,
    /// A sum chain regroups into a tree (`lir::opt::Opt::reassociate`): the processor runs independent
    /// additions at once and has the registers for the partial sums (`lir::ir::Package::sum_trees`).
    pub(package) sum_trees: bool,
    /// The instructions a halving step of a vector's lane sum takes past the scalar addition it replaces
    /// (`lir::ir::Package::vec_reduce`): 0 on arm64 (ADDV) and x86-64 (PSHUFD, PADDD in registers), 4 on
    /// wasm32, whose shuffle reads its operand twice (a `local.tee` and two `local.get`).
    pub(package) vector_reduce: u8,
    /// The native backend keeps a 64-bit integer in one register (wasm32 one value) and computes a 64-bit
    /// high product (`O_MULHU`; wasm32 from 32-bit halves): the optimizer splits a 128-bit integer into its
    /// two words (`lir::ir::Package::pairs`).
    pub(package) pairs: bool,
    /// Every processor converts IEEE binary16 values to and from f32 (arm64's FCVT); else only one with
    /// its feature does (x86-64's `f16c`). `lir::ir::Package::half`.
    pub(package) half_cvt: bool,
    /// The optimizer lowers a switch of ranges or many values to compares and branches, but a dense one the
    /// native backend reads from a table of values or branches through a table of branches
    /// (`lir::ir::Package::switch_tree`).
    pub(package) switch_tree: bool,
    /// The backend reads a switch's constants from a table (`lir::switches::switch_lookup`) and branches
    /// through a table whose entries pass arguments; else (wasm32's `br_table`) a dense switch stays only
    /// when its cases pass none (`lir::ir::Package::switch_tables`).
    pub(package) switch_tables: bool,
    pub(package) simd_backend: str<'static>, // `std/simd/backend/<name>.spc`
    /// The C headers whose functions are the C compiler's intrinsics, space-separated: no object defines
    /// them, so a native backend expands each call from its template (`target::intrin`), and a call of
    /// one it has none for is a build error.
    pub(package) intrinsics: str<'static>,
}

/// A calling convention: how arguments and results pass, the callee-saved registers, varargs and
/// struct returns. The native backends lower LIR calls through it.
pub(package) struct CallConv {
    pub(package) name: str<'static>,
    pub(package) va_list_bytes: u8, // C `va_list`: a pointer, or the register save area's record
    /// The vector copies a vectorized loop interleaves, 0 for the instruction set's (`Isa.vector_copies`):
    /// 2 under Microsoft x64, whose caller-saved xmm0..xmm5 hold 2 copies' values (past them, each
    /// register a body takes is saved and restored).
    pub(package) vector_copies: u8,
    /// A homogeneous float aggregate passes one element per register (`lir::ir::Package::hfa_regs`).
    pub(package) hfa_regs: bool,
    /// The largest aggregate the backend copies, 0 for the instruction set's (`Isa.arg_copy`): 8 under
    /// Microsoft x64, which passes a larger one as its address (`lir::ir::Package::arg_copy`).
    pub(package) arg_copy: u32,
    /// The largest aggregate result C's convention returns in registers, 0 for the instruction set's
    /// (`Isa.ret_regs`): 8 under Microsoft x64, which returns a larger one through memory but a 128-bit
    /// integer (in xmm0; `lir::ir::Package::c_ret_regs`).
    pub(package) c_ret_regs: u32,
}

/// An object format: the object writer, relocations, section names and the linker.
pub(package) struct ObjFormat {
    pub(package) name: str<'static>,
    /// The rule of a `@unsafe(link_section)` name (`SEC_*`).
    pub(package) sections: u8,
    /// Symbols take hidden visibility.
    pub(package) hidden: bool,
    /// Shared-library code needs `-fPIC`.
    pub(package) pic: bool,
    /// The link flag that records a shared library's own name, which a program linking it loads it
    /// through; the name follows. Empty: none.
    pub(package) soname: str<'static>,
    /// How the linker reads a shared library's export list (`EXP_*`).
    pub(package) export_list: u8,
}

/// An operating system: one `@platform` name.
pub(package) struct Os {
    pub(package) name: str<'static>, // `@platform`, `--target`
    pub(package) variant: str<'static>, // the `std::target::Platform` variant
    /// The instruction set a `--target` of this system picks without `--arch`: an `ISAS` index, or -1
    /// for the host's.
    pub(package) isa_default: i8,
    /// The cross toolchain its builds need (`SDK_*`).
    pub(package) sdk: u8,
    /// The layout of its C headers and libraries under a sysroot (`SYSROOT_*`).
    pub(package) sysroot: u8,
    /// One of Apple's systems: Mach-O tools (`ar`, `strip`, `xcrun`) serve every one of them.
    pub(package) darwin: bool,
    /// Its C library comes from std (`std::rt::libc`, `std::rt::libm`), not from the system.
    pub(package) own_libc: bool,
    pub(package) exe_suffix: str<'static>,
    pub(package) shared_prefix: str<'static>,
    pub(package) shared_suffix: str<'static>,
    pub(package) libm: str<'static>, // the link flag of the C math library, empty when the C library holds it
    /// The dialect its C headers are read and its emitted C compiles under, after the default one (after a
    /// space; empty: the default): mingw-w64 declares the POSIX functions only outside strict ISO C.
    pub(package) c_std: str<'static>,
    /// The defines every C compile for it has, each after a space: the API level the headers declare.
    pub(package) c_defines: str<'static>,
    /// The link flags of an executable, each after a space: the main thread's 8 MiB stack.
    pub(package) exe_link: str<'static>,
    /// The NDK's directory of prebuilt toolchains for a build on this system (one universal darwin
    /// toolchain on macOS).
    pub(package) ndk_host: str<'static>,
}

/// A debug-information format: the line tables, frame descriptions and type records.
pub(package) struct Debug {
    pub(package) name: str<'static>,
}

/// One target: its parts (indexes into `ISAS`, `CALLCONVS`, `OBJFORMATS`, `OSES`, `DEBUGS`), its C data
/// model and its build facts.
/// `Target.dit`: no DIT, DIT on every CPU of the target, DIT where HWCAP reports it.
pub(package) const DIT_NONE: u8 = 0;
pub(package) const DIT_ALWAYS: u8 = 1;
pub(package) const DIT_HWCAP: u8 = 2;
/// The kernel's HWCAP_DIT (arch/arm64/include/uapi/asm/hwcap.h).
pub(package) const DIT_HWCAP_BIT: u64 = 1u64 << 24;
/// HWCAP_SVE of AT_HWCAP (arch/arm64/include/uapi/asm/hwcap.h): `Target.sve_hwcap`.
pub(package) const SVE_HWCAP_BIT: u64 = 1u64 << 22;

pub(package) struct Target {
    pub(package) isa: u8,
    pub(package) cc: u8,
    pub(package) obj: u8,
    pub(package) os: u8,
    pub(package) debug: u8,
    pub(package) triple: str<'static>, // the C compiler's `-target`
    pub(package) long_bytes: u8, // C `long`: 8 under LP64, 4 under LLP64 and ILP32
    /// C `long double`: 64 (an IEEE double), 80 (the x87 extended format) or 128 (IEEE quadruple).
    pub(package) long_double_bits: u8,
    pub(package) big_endian: bool,
    pub(package) red_zone: u16, // bytes below the stack pointer a leaf function may use
    pub(package) page_bytes: u32,
    /// The CPU features every build has, closed under `implies`.
    pub(package) features: cf::CpuFeatureSet,
    /// The features no machine of the target has.
    pub(package) never: cf::CpuFeatureSet,
    /// The levels an optimized build chooses at run time beyond `features`, `;` between levels, each a
    /// `--target-feature` list holding the one before: the `simd_levels`, whose copies the native code
    /// generators make (arm64 Linux: LSE and RCPC, then CSSC too, the copies of the functions those
    /// change). Empty for none.
    pub(package) run_time: str<'static>,
    /// Per level of `run_time`, the `getauxval(AT_HWCAP)` and `getauxval(AT_HWCAP2)` bits that report its
    /// features (two words a level, up to two levels): the native registry's start-up reads them (no CPU
    /// detector module joins the program). Zeros for none.
    pub(package) run_time_hwcap: [u64; 4],
    /// The C compiler's atomics go through compiler-rt's helpers (`-moutline-atomics`), which choose LSE or
    /// exclusive loads and stores by the CPU once at start-up, where the build's features lack LSE: an
    /// arm64 target whose C tree is its only build (Windows arm64, no native backend) takes LSE so.
    pub(package) outline_atomics: bool,
    /// How an arm64 `@constant_time` body turns on PSTATE.DIT (data-independent timing) while it runs:
    /// `DIT_NONE`, `DIT_ALWAYS` (every CPU of the target has FEAT_DIT), or `DIT_HWCAP` (where the
    /// kernel's HWCAP bit `DIT_HWCAP_BIT` reports it: the start-up stores it in the byte `__sc_dit`).
    pub(package) dit: u8,
    /// The kernel reports SVE in bit `SVE_HWCAP_BIT` of `getauxval(AT_HWCAP)`: a native build without `sve`
    /// stores it at start-up in the byte `__sc_sve`, which its vector loops' masked last iterations test
    /// (`lir::ir::SYS_SVE`).
    pub(package) sve_hwcap: bool,
    /// The `-mcpu` of a build with aarch64 features beyond the baseline, empty for `-march`.
    pub(package) mcpu: str<'static>,
    pub(package) apple_sdk: str<'static>, // the Apple SDK platform name of a `SYSROOT_APPLE` system
    pub(package) cenv: u8, // its C environment row (`bindgen::ctarget_data::ROWS`)
    /// Release archive filename published on GitHub Releases; empty when no native release ships.
    pub(package) release_asset: str<'static>,
    /// Whether automatic software prefetch insertion for indirect gather/scatter loops is profitable
    /// (`lir::ir::Package::sw_prefetch`). True on x86-64 and non-Apple AArch64; false on Apple Silicon
    /// (hardware DMP + wide OoO ROB) and wasm32 (no-op).
    pub(package) sw_prefetch: bool,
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

/// Any name of letters, digits, `_`, `.` and `$`.
pub(package) const SEC_PLAIN: u8 = 0;
/// `segment,section` with up to three more parts, each part at most 16 bytes.
pub(package) const SEC_MACHO: u8 = 1;
/// A plain name for data only: every function is in the code section.
pub(package) const SEC_DATA_ONLY: u8 = 2;

/// GNU version script (`exports.map` + `-Wl,--version-script=`).
pub(package) const EXP_VERSION_SCRIPT: u8 = 0;
/// Mach-O exported symbol list (`exports.txt` + `-Wl,-exported_symbols_list,`).
pub(package) const EXP_MACHO: u8 = 1;
/// COFF module definition file (`exports.def`).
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
    CallConv { name: "win64", va_list_bytes: 8, vector_copies: 2, hfa_regs: false, arg_copy: 8, c_ret_regs: 8 },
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

// The `@platform` bit order: append only, since a mask bit and a `Platform` discriminant are an index.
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

// The features `names` (space-separated) of instruction set `isa`, closed under `implies`.
const fn feats(names: str<'static>, isa: u8) cf::CpuFeatureSet {
    return cf::close(named(names, isa));
}

// The features `names` (space-separated) of instruction set `isa`.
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

// A row with the facts most targets share: no `-mcpu`, no Apple SDK.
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
        run_time_hwcap: [0, 0, 0, 0],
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

// An Apple system's row: Apple's SDK, no SVE on any of its machines.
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

// The baselines: a macOS aarch64 machine is at least the M1 (Apple clang's default CPU, `apple-m1`), an
// iOS one the A7 the iOS 13 floor allows; macOS x86_64 and the iOS simulator are `core2` (Apple clang's
// default `penryn` adds SSE4.1, but GCC on Darwin and clang for deployment targets before 10.12 stop at
// `core2`); Android x86_64 has its ABI's SSE4.2 and POPCNT; wasm32 has SIMD128, which every major engine
// runs.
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
    linux_a64.run_time = "+lse,+rcpc;+lse,+rcpc,+cssc";
    // The kernel's HWCAP_ATOMICS, HWCAP_LRCPC and HWCAP2_CSSC (arch/arm64/include/uapi/asm/hwcap.h).
    linux_a64.run_time_hwcap = [1u64 << 8 | 1u64 << 15, 0, 1u64 << 8 | 1u64 << 15, 1u64 << 34];
    linux_a64.dit = DIT_HWCAP;
    linux_a64.sve_hwcap = true;
    let mut android_x86 = x86(
        row(ISA_X86, CC_SYSV, OBJ_ELF, OS_ANDROID, "x86_64-linux-android24", 6),
        "sse2 sse3 ssse3 sse4.1 sse4.2 popcnt cx16",
    );
    android_x86.long_double_bits = 128;
    let android_a64 = a64(row(ISA_A64, CC_AAPCS, OBJ_ELF, OS_ANDROID, "aarch64-linux-android24", 7), "neon");
    let mut win_x86 = x86(row(ISA_X86, CC_WIN64, OBJ_COFF, OS_WINDOWS, "x86_64-w64-mingw32", 8), "sse2");
    win_x86.long_bytes = 4;
    win_x86.red_zone = 0;
    win_x86.release_asset = "super-c-windows-x86_64.zip";
    let mut win_a64 = a64(row(ISA_A64, CC_WIN_A64, OBJ_COFF, OS_WINDOWS, "aarch64-w64-mingw32", 9), "neon");
    win_a64.long_bytes = 4;
    win_a64.long_double_bits = 64;
    win_a64.outline_atomics = true;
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

/// Every target, one row per (`Os`, `Isa`) pair the compiler builds for.
pub(package) const TARGETS: [Target; 11] = targets();

/// The index of the `TARGETS` row of operating system `os` and instruction set `isa` (`OSES` and
/// `ISAS` indexes), or -1 when the pair is no target.
pub(package) const fn find(os: i32, isa: i32) i32 {
    let t: []Target = TARGETS;
    for i in 0..t.len() {
        if t[i].os as i32 == os && t[i].isa as i32 == isa {
            return i as i32;
        }
    }
    return -1;
}

/// The `TARGETS` row of `os` and `isa`; none when the pair is no target.
pub(package) const fn target_of(os: i32, isa: i32) Option<Target> {
    let k = find(os, isa);
    if k < 0 {
        return None;
    }
    let t: []Target = TARGETS;
    return Some(t[k as usize]);
}

// An unknown instruction set (`--arch` absent where no host decides it): 64-bit, no features of its own.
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

/// Instruction set `isa` (an `ISAS` index, or -1 for an unknown one).
pub(package) const fn isa(isa: i32) Isa {
    let t: []Isa = ISAS;
    if isa < 0 || isa as usize >= t.len() {
        return UNKNOWN_ISA;
    }
    return t[isa as usize];
}

/// Operating system `os` (an `OSES` index).
pub(package) const fn os(os: i32) Os {
    let t: []Os = OSES;
    return t[os as usize];
}

/// The object format of operating system `os`: every target of one system shares it.
/// The calling convention of `(os, isa)`; the first one when the pair is no target.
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

/// The `@arch` names (`is_isa`) or the `@platform` names: a name's index is its bit in the attribute's
/// mask, and the index of its `std::target` variant.
pub(package) const fn axis_names(is_isa: bool) Slice<'static, str<'static>> {
    if is_isa {
        return ISA_NAMES;
    }
    return OS_NAMES;
}

/// The `std::target` enum variants of the `@arch` axis (`is_isa`) or the `@platform` axis, in
/// `axis_names` order.
pub(package) const fn axis_variants(is_isa: bool) Slice<'static, str<'static>> {
    if is_isa {
        return ISA_VARIANTS;
    }
    return OS_VARIANTS;
}

/// The index of the `@platform` name (`is_isa` false) or `@arch` name `name`, -1 for an unknown name.
pub(package) const fn axis_index(name: str, is_isa: bool) i32 {
    let ns = axis_names(is_isa);
    for i in 0..ns.len() {
        if ns[i] == name {
            return i as i32;
        }
    }
    return -1;
}

/// The names of one axis for a diagnostic: `a, b, or c`.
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

/// The CPU features every build for `os` and `isa` has, none when the pair is no target.
pub(package) const fn baseline(os: i32, isa: i32) cf::CpuFeatureSet {
    return switch target_of(os, isa) {
        Some(t) => t.features,
        None => NO_FEATURES,
    };
}

/// Whether every target of instruction set `isa` has feature `k` in its baseline.
pub(package) const fn baseline_everywhere(k: usize, isa: i32) bool {
    let t: []Target = TARGETS;
    for i in 0..t.len() {
        if t[i].isa as i32 == isa && !cf::has(t[i].features, k) {
            return false;
        }
    }
    return true;
}

/// The predefined C macros outside the implementation's namespace, which a strict `-std=cN` removes on
/// every target that defines them.
pub(package) const STRICT_UNDEFINED: [str<'static>; 5] = ["linux", "unix", "WIN32", "WIN64", "WINNT"];

/// The operating system the compiler runs on (an `OSES` index).
pub(package) const fn host_os() i32 {
    return PLATFORM as i32;
}

/// The instruction set the compiler runs on (an `ISAS` index).
pub(package) const fn host_isa() i32 {
    return ARCH as i32;
}

/// ASCII lowercase byte.
pub(package) const fn asm_lower(c: u8) u8 {
    if c >= b'A' && c <= b'Z' {
        return c + 32;
    }
    return c;
}

/// Skip spaces and tabs at `*i`.
pub(package) const fn asm_ws(s: str, i: &mut usize) {
    while *i < s.len() && (s.byte_at(*i) == b' ' || s.byte_at(*i) == b'\t') {
        *i += 1;
    }
}

/// Consume byte `c` after spaces; false when it is not next.
pub(package) const fn asm_eat(s: str, i: &mut usize, c: u8) bool {
    let mut j = *i;
    asm_ws(s, &mut j);
    if j < s.len() && s.byte_at(j) == c {
        *i = j + 1;
        return true;
    }
    return false;
}

/// Whether `c` is an assembler identifier character (`allow_at`: include `@`).
pub(package) const fn asm_is_ident(c: u8, first: bool, allow_at: bool) bool {
    return c >= b'a' && c <= b'z' || c >= b'A' && c <= b'Z' || c == b'_' || c == b'.' || c == b'$' || allow_at && c == b'@' || !first && c >= b'0' && c <= b'9';
}

/// The identifier at `*i` after spaces, empty when none.
pub(package) const fn asm_word<'a>(s: str<'a>, i: &mut usize, allow_at: bool) str<'a> {
    asm_ws(s, i);
    let st = *i;
    while *i < s.len() && asm_is_ident(s.byte_at(*i), *i == st, allow_at) {
        *i += 1;
    }
    return s.slice(st, *i);
}

/// Parse an integer literal at `*i`: optional leading `#` (`allow_hash`), optional sign (`allow_sign`),
/// optional `0b` binary (`allow_bin`), and `0x` hex.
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
